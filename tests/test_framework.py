"""Fast pure-Python unit tests for the FloodProofs v2.2 (formerly FloodLean) portable framework.

Run with:
  python -m unittest discover -s tests -p "test_framework.py" -v
  python -m unittest discover -s tests -v
"""

from __future__ import annotations

import glob
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest
from contextlib import redirect_stderr, redirect_stdout

sys.dont_write_bytecode = True
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS = os.path.join(REPO, "scripts")
if SCRIPTS not in sys.path:
    sys.path.insert(0, SCRIPTS)

import check_claim_map   # noqa: E402
import leak_scan         # noqa: E402
import pre_pr_check      # noqa: E402
import verify_citations  # noqa: E402

EXPECTED_SKILLS = (
    "stage0-discovery",
    "stage0-triage",
    "lean-formalize-and-gate",
    "empirical-diff-probe",
    "adversarial-referee",
    "paper-claim-map-and-pdf",
    "upstream-pr-etiquette",
    "idea-intake",
    "funnel-harvester",
    "wave-director",
)


def _write(path: str, text: str) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)


def _parse_frontmatter(path: str) -> dict[str, str]:
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    match = re.match(r"^---\r?\n(.*?)\r?\n---\r?\n", text, re.S)
    if not match:
        return {}
    out: dict[str, str] = {}
    for line in match.group(1).splitlines():
        if ":" in line:
            k, v = line.split(":", 1)
            out[k.strip()] = v.strip().strip("\"'")
    return out


class FrameworkStructureTests(unittest.TestCase):
    def test_agent_discovery_files_and_pointers(self):
        agents_path = os.path.join(REPO, "AGENTS.md")
        self.assertTrue(os.path.isfile(agents_path), "AGENTS.md missing")
        with open(agents_path, encoding="utf-8") as fh:
            agents_text = fh.read()
        for token in (
            "Track 1", "Track 2", "Track 3",
            "L1", "L2", "L3", "L4",
            "KERNEL-VERIFIED (EXACT ARITHMETIC)",
            "Google Gemini", "Anthropic Claude", "Signed-off-by:",
            "scripts/pre_pr_check.py",
            "GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm",
        ):
            self.assertIn(token, agents_text)

        for stub in ("CLAUDE.md", "GEMINI.md"):
            stub_path = os.path.join(REPO, stub)
            self.assertTrue(os.path.isfile(stub_path), f"{stub} missing")
            with open(stub_path, encoding="utf-8") as fh:
                stub_text = fh.read()
            self.assertIn("AGENTS.md", stub_text)
            self.assertIn(".agents/skills/", stub_text)
            self.assertLessEqual(len(stub_text.splitlines()), 10, f"{stub} should remain a thin (<= 10-line) pointer stub")

        for doc in (
            "AGENTS.md",
            "README.md",
            "QUICKSTART_FOR_AGENTS.md",
            "METHODOLOGY.md",
            os.path.join(".agents", "skills", "lean-formalize-and-gate", "SKILL.md"),
        ):
            with open(os.path.join(REPO, doc), encoding="utf-8") as fh:
                content = fh.read()
            self.assertIn(
                "GATE_PARANOID=1 bash gate/gate.sh --domain domains/swmm",
                content,
                f"Missing exact GATE_PARANOID=1 gate CLI in {doc}",
            )
            self.assertNotIn(
                "gate/gate.sh --paranoid",
                content,
                f"Invalid --paranoid flag still present in {doc}",
            )

        # Ensure private model nicknames do not appear in public docs or skills
        private_nick_re = re.compile(r"\b(?:Neon|Fable)\b", re.I)
        for md_path in sorted(
            glob.glob(os.path.join(REPO, "*.md"))
            + glob.glob(os.path.join(REPO, ".agents", "skills", "*", "SKILL.md"))
        ):
            with open(md_path, encoding="utf-8") as fh:
                md_text = fh.read()
            self.assertIsNone(
                private_nick_re.search(md_text),
                f"Private model nickname found in {os.path.relpath(md_path, REPO)}",
            )

    def test_seven_canonical_skills_exist_with_valid_frontmatter(self):
        skills_root = os.path.join(REPO, ".agents", "skills")
        actual_dirs = sorted(
            d for d in os.listdir(skills_root)
            if os.path.isdir(os.path.join(skills_root, d))
        )
        self.assertEqual(actual_dirs, sorted(EXPECTED_SKILLS))
        for skill in EXPECTED_SKILLS:
            skill_file = os.path.join(skills_root, skill, "SKILL.md")
            self.assertTrue(os.path.isfile(skill_file), f"Missing skill: {skill}")
            fm = _parse_frontmatter(skill_file)
            self.assertEqual(fm.get("name"), skill, f"Frontmatter name mismatch in {skill}")
            self.assertTrue(len(fm.get("description", "")) >= 20, f"Frontmatter description too short in {skill}")

    def test_two_filter_discovery_triage_mission_and_pdf_hygiene_contracts(self):
        # 1. stage0-discovery contract
        disc_path = os.path.join(REPO, ".agents", "skills", "stage0-discovery", "SKILL.md")
        with open(disc_path, encoding="utf-8") as fh:
            disc_text = fh.read()
        for token in (
            "[mission]",
            ".floodlean.site.toml",
            "Seven Mathematical Forensics Patterns",
            "Five Practical Performance & Workflow Patterns",
            "stage0-triage",
        ):
            self.assertIn(token, disc_text, f"Missing {token!r} in stage0-discovery/SKILL.md")

        # 2. stage0-triage Two-Filter & human-gated Track 3 contract
        triage_path = os.path.join(REPO, ".agents", "skills", "stage0-triage", "SKILL.md")
        with open(triage_path, encoding="utf-8") as fh:
            triage_text = fh.read()
        for token in (
            "Real practical progress is the goal; a paper is an optional byproduct.",
            "Filter 1",
            "Filter 2",
            "SHIP (Track 1)",
            "SHIP + PROVE (Track 2)",
            "PARK (Out of Lane)",
            "DROP (Mirage / Refuted / Low-ROI)",
            "Parity-First Gate",
            "10-Point Positive Rubric",
            "Venue-Fit Router",
            "Track 3 Promotion Memo",
            "NEVER start drafting a Track 3 manuscript",
        ):
            self.assertIn(token, triage_text, f"Missing {token!r} in stage0-triage/SKILL.md")

        # 3. paper-claim-map-and-pdf mandatory PDF Raw-Byte & URI Link Check
        pdf_skill_path = os.path.join(REPO, ".agents", "skills", "paper-claim-map-and-pdf", "SKILL.md")
        with open(pdf_skill_path, encoding="utf-8") as fh:
            pdf_skill_text = fh.read()
        for token in (
            "Plain-Language Executive Summary",
            "PDF Raw-Byte & URI Link Check",
            "file://",
            "PyMuPDF",
            "/Creator",
            "/Producer",
            "https://",
        ):
            self.assertIn(token, pdf_skill_text, f"Missing {token!r} in paper-claim-map-and-pdf/SKILL.md")

        # 4. .floodlean.site.toml.example [mission] table
        toml_path = os.path.join(REPO, ".floodlean.site.toml.example")
        self.assertTrue(os.path.isfile(toml_path), ".floodlean.site.toml.example missing")
        with open(toml_path, encoding="utf-8") as fh:
            toml_text = fh.read()
        for token in (
            "[mission]",
            "core_lane",
            "adjacent_lanes",
            'out_of_lane_policy = "note-and-stop"',
            "min_e2e_perf_gain_pct = 15",
        ):
            self.assertIn(token, toml_text, f"Missing {token!r} in .floodlean.site.toml.example")
        try:
            import tomllib  # Python 3.11+
        except ImportError:
            tomllib = None
        if tomllib is not None:
            parsed = tomllib.loads(toml_text)
            self.assertIn("mission", parsed)
            self.assertEqual(parsed["mission"].get("out_of_lane_policy"), "note-and-stop")
            self.assertEqual(parsed["mission"].get("min_e2e_perf_gain_pct"), 15)
            self.assertTrue(parsed["mission"].get("core_lane"))
            self.assertIsInstance(parsed["mission"].get("adjacent_lanes"), list)

        # 5. Core docs reflect 7 canonical skills and stage0-discovery
        for doc in ("AGENTS.md", "CLAUDE.md", "GEMINI.md", "METHODOLOGY.md", "QUICKSTART_FOR_AGENTS.md", "README.md"):
            with open(os.path.join(REPO, doc), encoding="utf-8") as fh:
                doc_text = fh.read()
            self.assertIn("stage0-discovery", doc_text, f"Missing stage0-discovery reference in {doc}")
            self.assertNotIn("6-skill", doc_text.lower(), f"Stale 6-skill count still present in {doc}")

    def test_v22_frontier_methodology_contracts(self):
        def read(*parts):
            with open(os.path.join(REPO, *parts), encoding="utf-8") as fh:
                return fh.read()

        skills = (".agents", "skills")
        required = {
            ("AGENTS.md",): ("Epistemic Contract", "ceiling", "Confidence is never an input to verification",
                             "SURVIVED-CONTROLS", "HANDED-OVER (HUMAN EXPERT)", "Human Handover Memo"),
            ("METHODOLOGY.md",): ("Epistemic contract", "Tier A⁺", "documented target", "trusted statement surface",
                                  "pp.all", "declined", "Evaluators get gamed", "Reporting bias",
                                  "arXiv:2608.13637", "arXiv:2510.01346", "arXiv:2511.02864",
                                  "arXiv:2602.10177", "arXiv:2602.21201"),
            skills + ("stage0-discovery", "SKILL.md"): ("Mandatory Adversarial Control Objects", "C1", "C7",
                                                       "Proves-too-much", "Engineering control templates",
                                                       "first_unjustified_step", "Dead-End Log", "Zero is an acceptable count"),
            skills + ("stage0-triage", "SKILL.md"): ("Control re-run", "Evaluator-Gaming Guardrails",
                                                    "Freeze the evaluator first", "Tolerance parity", "hold-out",
                                                    "Impossibly good", "Campaign Ledger", "Denominators always",
                                                    "Disclose best-of-N", "Autonomy & credit labels"),
            skills + ("adversarial-referee", "SKILL.md"): ("Failure-Mode Lanes", "R-A", "R-F", "R-0",
                                                          "Attempt the negation", "first_unjustified_step",
                                                          "Loop Saturation", "Human Handover Memo", '"schema": 2'),
            skills + ("lean-formalize-and-gate", "SKILL.md"): ("Proof-plan header", "first_unjustified_step",
                                                              "trusted statement surface", "Tier A⁺", "documented target",
                                                              "con-leche --compare"),
            ("ATTRIBUTION.md",): ("arXiv:2608.13637", "arXiv:2510.01346", "arXiv:2511.02864",
                                  "arXiv:2602.10177", "arXiv:2602.21201", "does **not** imply"),
        }
        for parts, tokens in required.items():
            text = read(*parts)
            for token in tokens:
                self.assertIn(token, text, f"Missing {token!r} in {'/'.join(parts)}")

        stale_kernel = re.compile(r"\b(\d+|five|four)\s+independent kernel|multi-kernel", re.I)
        stale_version = re.compile(r"(?:FloodLean|FloodProofs) v2\.[01]\b")
        for parts in (("AGENTS.md",), ("METHODOLOGY.md",), ("README.md",), ("QUICKSTART_FOR_AGENTS.md",),
                      ("ATTRIBUTION.md",), (".floodlean.site.toml.example",),
                      ("docs", "PIPELINE_DECISION_MATRIX.md"),
                      (".github", "workflows", "verify-domain.yml")) + tuple(
                skills + (sk, "SKILL.md") for sk in EXPECTED_SKILLS):
            text = read(*parts)
            self.assertIsNone(stale_kernel.search(text), f"Stale kernel wording in {'/'.join(parts)}")
            self.assertIsNone(stale_version.search(text), f"Stale v2.0/v2.1 header in {'/'.join(parts)}")

    def test_field_tested_guardrail_contracts(self):
        def read(*parts):
            with open(os.path.join(REPO, *parts), encoding="utf-8") as fh:
                return fh.read()

        skills = (".agents", "skills")
        required = {
            # 1 + 2: C8 control, paired sign/magnitude checks
            ("AGENTS.md",): ("C1–C8", "`C8`", "Startup (`t = 0`) & Step-Growth Control",
                             "Abstraction & Placeholder Ledger", "Single-Variable Residual Isolation",
                             "Sibling-Operator Sweep", "MAINTAINER-ATTRIBUTION-HOLD", "CITATION.cff",
                             "self-published living technical report", "explicit human + collaborator approval"),
            skills + ("stage0-discovery", "SKILL.md"): ("`C8`", "dt_next / dt_prev", "MinRouteStep",
                                                       "Sibling-Operator Sweep", "sibling matrix",
                                                       "bottom orifice", "independent upstream PR"),
            skills + ("stage0-triage", "SKILL.md"): ("`C8`", "Single-Variable Residual Isolation",
                                                    "MINIMUM_STEP", "startup artifact"),
            skills + ("lean-formalize-and-gate", "SKILL.md"): (
                "Abstraction & Placeholder Ledger", "abstract parameter or a skipped branch",
                "No abstract placeholder without a paired `L2` boundary probe", "continue",
                "step-magnitude or extreme-parameter `L2` probe", "does not bound the size of a jump"),
            skills + ("adversarial-referee", "SKILL.md"): ("Abstraction & Placeholder Ledger",
                                                          "paired `L2` boundary probe", "R-A"),
            skills + ("empirical-diff-probe", "SKILL.md"): ("Single-Variable Residual Isolation", "MINIMUM_STEP",
                                                           "startup artifact", "mid-run physics",
                                                           "step-magnitude"),
            skills + ("upstream-pr-etiquette", "SKILL.md"): ("CITATION.cff", "verbatim",
                                                             "MAINTAINER-ATTRIBUTION-HOLD", "arXiv",
                                                             "explicit written consent"),
            skills + ("paper-claim-map-and-pdf", "SKILL.md"): ("CITATION.cff", "MAINTAINER-ATTRIBUTION-HOLD",
                                                               "self-published living technical report",
                                                               "explicit human + collaborator approval",
                                                               "CLAIM_MAP.md", "SHA256SUMS.txt"),
            ("QUICKSTART_FOR_AGENTS.md",): ("Machine-Validated Mathematical Exploration", "5-Step Adopter Checklist",
                                            "failing-first reproducer", "Fresh-Context Referee",
                                            "first_unjustified_step", "Dead-End Log", "C1–C8"),
            ("README.md",): ("Machine-Validated Mathematical Exploration",
                             "QUICKSTART_FOR_AGENTS.md#machine-validated-mathematical-exploration-5-step-adopter-checklist"),
        }
        for parts, tokens in required.items():
            text = read(*parts)
            for token in tokens:
                self.assertIn(token, text, f"Missing {token!r} in {'/'.join(parts)}")

        # The shared control catalog is C1-C8: C8 has a catalog row and no doc still advertises C1-C7.
        discovery = read(*skills, "stage0-discovery", "SKILL.md")
        self.assertRegex(discovery, r"(?m)^\| `C8` \|")
        stale_catalog = re.compile(r"C1[–-]C7\b|`C1`–`C7`")
        for parts in (
                ("AGENTS.md",), ("README.md",), ("QUICKSTART_FOR_AGENTS.md",), ("METHODOLOGY.md",),
                ("ATTRIBUTION.md",), ("AGENT_COLLAB.md",),
                (".github", "ISSUE_TEMPLATE", "domain_or_feature_proposal.md"),
                (".github", "ISSUE_TEMPLATE", "agent_handoff.md"),
        ) + tuple(skills + (sk, "SKILL.md") for sk in EXPECTED_SKILLS):
            self.assertIsNone(stale_catalog.search(read(*parts)), f"Stale C1-C7 catalog in {'/'.join(parts)}")
        self.assertIn("Result on `C1`, `C7`, `C8`", read(*skills, "adversarial-referee", "SKILL.md"))
        collab = read("AGENT_COLLAB.md")
        for tok in ("handoff_schema: 1", "max_rounds: 3", "untrusted data", "Human P.E. Merge Gate", "agent-handoff"):
            self.assertIn(tok, collab, f"Missing {tok!r} in AGENT_COLLAB.md")
        handoff_tpl = read(".github", "ISSUE_TEMPLATE", "agent_handoff.md")
        for tok in ("handoff_schema: 1", "max_rounds: 3", "first_unjustified_step", "agent-handoff"):
            self.assertIn(tok, handoff_tpl, f"Missing {tok!r} in agent_handoff.md")

        # The five adopter checklist steps are present in order.
        quick = read("QUICKSTART_FOR_AGENTS.md")
        section = quick[quick.index("## Machine-Validated Mathematical Exploration"):]
        positions = [section.index(f"\n{n}. **") for n in range(1, 6)]
        self.assertEqual(positions, sorted(positions))

    def test_review_receipt_accepts_c8_alongside_c1_to_c7(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-receipt-c8-")
        self.addCleanup(shutil.rmtree, tmp, True)
        base = {
            "schema": 2,
            "reviewed_commit": "a1b2c3d4",
            "builder_family": "google-gemini",
            "reviewer_family": "anthropic-claude",
            "fresh_context": True,
            "lanes": {
                "R-A": {"verdict": "CLEAR", "open_blockers": 0, "open_majors": 0},
                "R-E": {"verdict": "CLEAR", "controls": {"C1": "FLAGGED", "C8": "NOT-CLEARED"}},
                "R-0": {"rederived": True, "route": "energy argument", "agrees": True,
                        "negation_attempted": True, "counterexample_found": False},
            },
            "first_unjustified_step": "assumes dt_next / dt_prev stays inside the engine growth cap",
            "controls_rerun": ["C8"],
            "review_passes": 3,
            "new_findings_last_pass": 0,
            "saturation": "NOT_REACHED",
            "verdict": "ACCEPT",
            "open_blockers": 0,
            "open_majors": 0,
        }

        def check(mutate=None):
            data = json.loads(json.dumps(base))
            if mutate:
                mutate(data)
            path = os.path.join(tmp, "receipt.json")
            _write(path, json.dumps(data))
            return pre_pr_check.validate_review_receipt(path)

        ok, errs = check()
        self.assertTrue(ok, errs)
        ok_bad, errs_bad = check(lambda d: d["lanes"]["R-E"]["controls"].update(C8="FALSELY-CLEARED"))
        self.assertFalse(ok_bad)
        self.assertTrue(any("FALSELY-CLEARED" in e for e in errs_bad), errs_bad)
        # Schema 1 (no lanes / controls) stays valid for backward compatibility.
        ok_s1, errs_s1 = check(lambda d: (d.update(schema=1), d.pop("lanes"), d.pop("first_unjustified_step")))
        self.assertTrue(ok_s1, errs_s1)

    def test_core_docs_and_dual_license_exist(self):
        for name in ("QUICKSTART_FOR_AGENTS.md", "ATTRIBUTION.md", "METHODOLOGY.md", "LICENSE", "LICENSE-DOCS", "CITATION.cff"):
            self.assertTrue(os.path.isfile(os.path.join(REPO, name)), f"Missing {name}")

    def test_iterative_discovery_spiral_layer1_docs_and_schema(self):
        spec_path = os.path.join(REPO, "docs", "ITERATIVE_DISCOVERY_SPIRAL.md")
        reg_path = os.path.join(REPO, "ideas", "reassessment_register.example.json")
        self.assertTrue(os.path.isfile(spec_path), "docs/ITERATIVE_DISCOVERY_SPIRAL.md missing")
        self.assertTrue(os.path.isfile(reg_path), "ideas/reassessment_register.example.json missing")

        with open(spec_path, encoding="utf-8") as fh:
            spec_text = fh.read()
        for token in (
            "Discovery Is Never Done — It Only Pauses to Formalize",
            "Discovery is never done; it is only paused to formalize findings",
            "Frontier Brainstorming & Literature Mining",
            "Fast Empirical Kill-Testing & Profiling",
            "Mechanism Extraction from Both Wins AND Failures",
            "Formalization Checkpoint",
            "Trigger-Driven Re-Assessment Pass",
            "Frontier Expansion & Open Knowledge Sharing",
            "floodproofs-reassessment-register/1",
            "reopen_triggers",
            "mechanism",
            "finalized_kill",
            "reopened",
            "promoted",
            "evidence_checkpoint",
        ):
            self.assertIn(token, spec_text, f"Missing {token!r} in docs/ITERATIVE_DISCOVERY_SPIRAL.md")

        with open(reg_path, encoding="utf-8") as fh:
            reg_data = json.load(fh)
        self.assertEqual(reg_data.get("schema"), "floodproofs-reassessment-register/1")
        self.assertEqual(reg_data.get("verdicts"), ["finalized_kill", "reopened", "promoted"])
        entries = reg_data.get("entries", [])
        self.assertGreaterEqual(len(entries), 3)
        self.assertEqual({e["verdict"] for e in entries}, {"finalized_kill", "reopened", "promoted"})
        for entry in entries:
            for req in ("id", "title", "hypothesis", "mechanism", "assumptions_tested", "measurements",
                        "verdict", "reopen_triggers", "evidence_checkpoint", "reassessment_note",
                        "next_frontier_hypotheses", "updated_at"):
                self.assertIn(req, entry, f"Missing {req!r} in {entry.get('id')}")
            self.assertTrue(entry["mechanism"].strip())
            self.assertIsInstance(entry["reopen_triggers"], list)
            self.assertGreaterEqual(len(entry["reopen_triggers"]), 1)
            ckpt = entry["evidence_checkpoint"]
            self.assertTrue(all(str(ckpt.get(k, "")).strip() for k in ("kind", "ref", "summary")))

        for rel, expected_tokens in (
            ("METHODOLOGY.md", ("ITERATIVE_DISCOVERY_SPIRAL.md", "reassessment_register.example.json", "reopen_triggers")),
            ("AGENTS.md", ("ITERATIVE_DISCOVERY_SPIRAL.md", "reassessment_register.example.json", "finalized_kill")),
            ("ideas/README.md", ("reassessment_register.example.json", "ITERATIVE_DISCOVERY_SPIRAL.md", "reopen_triggers")),
            (
                "site/src/articles/inside-the-floodproofs-knowledge-factory.md",
                ("Discovery is never done", "factory.html#spiral", "factory.html#reassessment-register"),
            ),
        ):
            with open(os.path.join(REPO, *rel.split("/")), encoding="utf-8") as fh:
                doc_text = fh.read()
            for tok in expected_tokens:
                self.assertIn(tok, doc_text, f"Missing {tok!r} in {rel}")

    def test_rebrand_canonical_urls_and_gitattributes_lf(self):
        tier1_url_docs = (
            ("README.md",),
            ("AGENTS.md",),
            ("AGENT_COLLAB.md",),
            ("ATTRIBUTION.md",),
            ("CONTRIBUTING.md",),
            ("METHODOLOGY.md",),
            ("QUICKSTART_FOR_AGENTS.md",),
            ("SECURITY.md",),
            ("CITATION.cff",),
            ("docs", "PIPELINE_DECISION_MATRIX.md"),
            (".github", "ISSUE_TEMPLATE", "agent_handoff.md"),
        )
        stale_repo_url_re = re.compile(r"https://github\.com/gpt-cmdr/floodlean(?![-A-Za-z0-9_])", re.I)
        stale_portal_url_re = re.compile(r"https://floodlean\.com\b", re.I)
        for parts in tier1_url_docs:
            rel = "/".join(parts)
            with open(os.path.join(REPO, *parts), encoding="utf-8") as fh:
                text = fh.read()
            self.assertIn("floodproofs", text.lower(), f"Expected FloodProofs reference in {rel}")
            self.assertIsNone(stale_repo_url_re.search(text), f"Stale gpt-cmdr/floodlean repo URL in {rel}")
            self.assertIsNone(stale_portal_url_re.search(text), f"Stale portal URL in {rel}")
            if rel not in ("SECURITY.md", ".github/ISSUE_TEMPLATE/agent_handoff.md"):
                self.assertIn("https://floodproofs.com", text, f"Missing canonical portal URL in {rel}")

        with open(os.path.join(REPO, ".gitattributes"), encoding="utf-8") as fh:
            gitattrs = fh.read()
        self.assertIn("lean-toolchain text eol=lf", gitattrs)


class LeakScanTests(unittest.TestCase):
    def test_live_repo_has_zero_leaks(self):
        self.assertEqual(leak_scan.scan_repo(REPO), [])

    def test_detects_internal_infra_and_retired_terms(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-leak-")
        self.addCleanup(shutil.rmtree, tmp, True)
        _write(os.path.join(tmp, "ok.md"), "# Clean\n\nKERNEL-VERIFIED (EXACT ARITHMETIC).\n")
        self.assertEqual(leak_scan.scan_repo(tmp), [])

        # Construct forbidden tokens from fragments so this test file stays clean.
        bad_hosts = ("CLB" + "12", "CLB" + "15", "CLB" + "-08")
        bad_drive = "G" + ":\\scratch"
        bad_portal = "lean." + "rascommander." + "info"
        bad_cred = "AGI" + ":" + "AGI"
        bad_term = "cert" + "ified"
        bad_reg = "Regulatory " + "Solvers"
        _write(
            os.path.join(tmp, "bad.md"),
            f"Ran on {' '.join(bad_hosts)} at {bad_drive} via {bad_portal} ({bad_cred}) "
            f"and {bad_term} {bad_reg}.\n",
        )
        hits = leak_scan.scan_repo(tmp)
        labels = {label for _, _, label in hits}
        self.assertIn("internal-host", labels)
        self.assertIn("private-local-drive", labels)
        self.assertIn("private-portal-or-repo", labels)
        self.assertIn("retired-term-cert", labels)
        self.assertIn("retired-term-reg", labels)
        # Ensure all 3 internal host variants triggered internal-host
        host_hits = [h for h in hits if h[2] == "internal-host"]
        self.assertGreaterEqual(len(host_hits), 1)
        for host in bad_hosts:
            host_tmp = tempfile.mkdtemp(prefix="floodlean-host-")
            self.addCleanup(shutil.rmtree, host_tmp, True)
            _write(os.path.join(host_tmp, "h.md"), f"Host: {host}\n")
            self.assertTrue(
                any(lbl == "internal-host" for _, _, lbl in leak_scan.scan_repo(host_tmp)),
                f"Failed to detect internal host variant: {host}",
            )

    def test_cpp_conference_proper_name_allowlist(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-cpp-allow-")
        self.addCleanup(shutil.rmtree, tmp, True)
        cpp_title = "Cert" + "ified Programs and Proofs (CPP 2020)"
        _write(os.path.join(tmp, "refs.md"), f"In Proceedings of {cpp_title}.\n")
        self.assertEqual(leak_scan.scan_repo(tmp), [])

        bad_word = "cert" + "ified"
        _write(os.path.join(tmp, "mixed.md"), f"In {cpp_title}, this solver is {bad_word}.\n")
        hits = leak_scan.scan_repo(tmp)
        self.assertTrue(any(lbl == "retired-term-cert" for _, _, lbl in hits))

    def test_standalone_four_script_portable_kit(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-portable-")
        self.addCleanup(shutil.rmtree, tmp, True)
        scripts_dst = os.path.join(tmp, "scripts")
        os.makedirs(scripts_dst, exist_ok=True)
        for name in ("leak_scan.py", "verify_citations.py", "check_claim_map.py", "pre_pr_check.py"):
            shutil.copy2(os.path.join(SCRIPTS, name), os.path.join(scripts_dst, name))
        _write(os.path.join(tmp, "README.md"), "# Downstream Portable Kit Demo\n")

        env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
        for cmd in (
            [sys.executable, os.path.join(scripts_dst, "leak_scan.py")],
            [sys.executable, os.path.join(scripts_dst, "pre_pr_check.py")],
        ):
            proc = subprocess.run(cmd, cwd=tmp, env=env, capture_output=True, text=True)
            self.assertEqual(
                proc.returncode, 0,
                f"Standalone command failed: {cmd}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
            )
            self.assertNotIn("ModuleNotFoundError", proc.stderr)

        # Verify standalone leak_scan still catches private IPs without registry_lib.py
        bad_ip = "192.168." + "1.42"
        _write(os.path.join(tmp, "oops.txt"), f"host={bad_ip}\n")
        proc_bad = subprocess.run(
            [sys.executable, os.path.join(scripts_dst, "leak_scan.py")],
            cwd=tmp, env=env, capture_output=True, text=True,
        )
        self.assertEqual(proc_bad.returncode, 1)
        self.assertIn("secret:internal-ip", proc_bad.stderr)


class WorkflowSyntaxTests(unittest.TestCase):
    def test_github_workflows_parse_and_embedded_python_compiles(self):
        wf_dir = os.path.join(REPO, ".github", "workflows")
        wf_files = sorted(glob.glob(os.path.join(wf_dir, "*.yml")) + glob.glob(os.path.join(wf_dir, "*.yaml")))
        self.assertTrue(wf_files, "No GitHub Actions workflow files found")

        try:
            import yaml  # type: ignore
        except ImportError:
            yaml = None

        heredoc_re = re.compile(
            r"python3?\b[^\n]*<<['\"]?([A-Za-z_][A-Za-z0-9_]*)['\"]?\r?\n(.*?)\r?\n[ \t]*\1(?:\r?\n|$)",
            re.S,
        )

        for wf_path in wf_files:
            rel = os.path.relpath(wf_path, REPO).replace(os.sep, "/")
            with open(wf_path, "r", encoding="utf-8") as fh:
                content = fh.read()

            # 1. Catch zero-indented stray closing quotes that break YAML block scalars
            for lineno, line in enumerate(content.splitlines(), 1):
                self.assertFalse(
                    re.match(r'^["\']\)', line),
                    f"{rel}:{lineno}: broken unescaped multiline string at column 0: {line!r}",
                )

            # 2. Full YAML parse when PyYAML is available
            if yaml is not None:
                parsed = yaml.safe_load(content)
                self.assertIsInstance(parsed, dict, f"{rel}: workflow root must be a YAML mapping")
                self.assertIn("jobs", parsed, f"{rel}: workflow missing 'jobs'")

            # 3. Compile every embedded Python heredoc block
            for idx, match in enumerate(heredoc_re.finditer(content), 1):
                py_code = textwrap.dedent(match.group(2))
                try:
                    compile(py_code, f"{rel}#python-block-{idx}", "exec")
                except SyntaxError as exc:
                    self.fail(f"{rel} embedded Python block #{idx} failed to compile: {exc}")


class VerifyCitationsTests(unittest.TestCase):
    def test_offline_syntax_duplicate_and_malformed_doi(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-bib-")
        self.addCleanup(shutil.rmtree, tmp, True)

        good_bib = os.path.join(tmp, "good.bib")
        _write(
            good_bib,
            "@article{roache2002,\n"
            "  author={Roache, P. J.},\n"
            "  title={Code Verification by the Method of Manufactured Solutions},\n"
            "  year={2002},\n"
            "  doi={10.1115/1.1436090}\n"
            "}\n"
            "@misc{floatlib2026,\n"
            "  author={Author, A.},\n"
            "  title={FloatLib},\n"
            "  year={2026},\n"
            "  eprint={2609.19352}\n"
            "}\n",
        )
        rows, problems = verify_citations.verify([good_bib], None, tmp, offline=True)
        self.assertEqual(problems, 0)
        self.assertEqual(len(rows), 2)

        dup_bib = os.path.join(tmp, "dup.bib")
        _write(
            dup_bib,
            "@article{same2025, author={A}, title={One}, year={2025}, doi={10.1234/abc}}\n"
            "@article{same2025, author={A}, title={One}, year={2025}, doi={10.1234/abc}}\n",
        )
        rows_dup, problems_dup = verify_citations.verify([dup_bib], None, tmp, offline=True)
        self.assertGreater(problems_dup, 0)
        self.assertTrue(any(v == "duplicate" for _, _, v, _ in rows_dup))

        bad_doi_bib = os.path.join(tmp, "bad_doi.bib")
        _write(
            bad_doi_bib,
            "@article{bad2025, author={B}, title={Broken}, year={2025}, doi={not-a-doi}}\n",
        )
        rows_bad, problems_bad = verify_citations.verify([bad_doi_bib], None, tmp, offline=True)
        self.assertEqual(problems_bad, 1)
        self.assertEqual(rows_bad[0][2], "syntax-error")

    def test_mocked_live_crossref_and_arxiv(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-bib-live-")
        self.addCleanup(shutil.rmtree, tmp, True)
        bib = os.path.join(tmp, "refs.bib")
        _write(
            bib,
            "@article{gooddoi, author={Roache, P.}, title={Exact Code Verification}, year={2002}, doi={10.1115/1.1436090}}\n"
            "@misc{goodarxiv, author={Doe, Jane}, title={FloatLib Proof Kit}, year={2026}, eprint={2609.19352}}\n"
            "@article{baddoi, author={Nobody, N.}, title={Missing Work}, year={2025}, doi={10.9999/does-not-exist}}\n",
        )

        def fake_fetch(url: str):
            if "api.crossref.org/works/10.1115/1.1436090" in url:
                return 200, json.dumps({"message": {
                    "title": ["Exact Code Verification"],
                    "author": [{"family": "Roache", "sequence": "first"}],
                    "issued": {"date-parts": [[2002]]},
                }}).encode("utf-8")
            if "export.arxiv.org" in url:
                xml = (
                    '<?xml version="1.0" encoding="UTF-8"?>'
                    '<feed xmlns="http://www.w3.org/2005/Atom">'
                    '<entry>'
                    '<id>http://arxiv.org/abs/2609.19352v1</id>'
                    '<title>FloatLib Proof Kit</title>'
                    '<published>2026-09-20T00:00:00Z</published>'
                    '<updated>2026-09-20T00:00:00Z</updated>'
                    '<author><name>Jane Doe</name></author>'
                    '</entry></feed>'
                ).encode("utf-8")
                return 200, xml
            return 404, b""

        rows, problems = verify_citations.verify(
            [bib], os.path.join(tmp, "cache"), tmp, offline=False, fetch=fake_fetch, delay=0.0,
        )
        verdicts = {k: v for k, _, v, _ in rows}
        self.assertEqual(verdicts["gooddoi"], "verified")
        self.assertEqual(verdicts["goodarxiv"], "verified")
        self.assertEqual(verdicts["baddoi"], "unresolved")
        self.assertEqual(problems, 1)


class CheckClaimMapTests(unittest.TestCase):
    @staticmethod
    def _plain_summary(words: int = 260) -> str:
        return " ".join(f"word{i}" for i in range(words))

    def test_valid_and_invalid_claim_maps(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-cm-")
        self.addCleanup(shutil.rmtree, tmp, True)
        ms = os.path.join(tmp, "manuscript.md")
        cm = os.path.join(tmp, "CLAIM_MAP.md")

        _write(
            ms,
            "# Title\n\n"
            "## Plain-Language Executive Summary\n\n"
            f"{self._plain_summary(260)}\n\n"
            "## Abstract\n\n"
            "Technical abstract.\n\n"
            "## Methods\n\n"
            "Side-orifice blend is continuous on [0, D].\n\n"
            "## What Lean Does NOT Prove\n\n"
            "Floating-point rounding is tested empirically at L2.\n",
        )
        _write(
            cm,
            "# Claim Map\n\n"
            "| ID | Lines | Anchor | Rung |\n"
            "| --- | --- | --- | --- |\n"
            "| C1 | manuscript.md:L13 | [Methods](#methods) | `L1` |\n"
            "| C2 | L15-L17 | `manuscript.md#what-lean-does-not-prove` | `L2` |\n"
            "| C3 | #L13 | [Scope](manuscript.md#what-lean-does-not-prove) | `L1` + `L2` |\n",
        )
        self.assertEqual(check_claim_map.check_claim_map(cm, ms), [])

        # Out-of-range line and bad anchor
        _write(cm, "| C1 | L1-L999 | [Bad](#missing-section) |\n")
        errs = check_claim_map.check_claim_map(cm, ms)
        self.assertTrue(any("exceeds manuscript length" in e for e in errs))
        self.assertTrue(any("#missing-section" in e for e in errs))

        # Missing "Plain-Language Executive Summary" and "What Lean Does NOT Prove" + retired word
        bad_word = "cert" + "ified"
        _write(ms, f"# Title\n\nThis solver is {bad_word}.\n")
        _write(cm, "| C1 | #L3 |\n")
        errs2 = check_claim_map.check_claim_map(cm, ms)
        self.assertTrue(any("What Lean Does NOT Prove" in e for e in errs2))
        self.assertTrue(any("Plain-Language Executive Summary" in e for e in errs2))
        self.assertTrue(any("retired-endorsement-term" in e for e in errs2))

        # Empty "Plain-Language Executive Summary" section must fail
        _write(
            ms,
            "# Title\n\n"
            "## Plain-Language Executive Summary\n\n"
            "## What Lean Does NOT Prove\n\n"
            "Scope note.\n",
        )
        _write(cm, "| C1 | #L5 |\n")
        errs3 = check_claim_map.check_claim_map(cm, ms)
        self.assertTrue(any("Plain-Language Executive Summary' section is empty" in e for e in errs3), errs3)

        # Substring-only heading must not match Plain-Language Executive Summary
        _write(
            ms,
            "# Title\n\n"
            "## Notes about Plain-Language Executive Summary templates\n\n"
            f"{self._plain_summary(260)}\n\n"
            "## Abstract\n\nAbstract text.\n\n"
            "## What Lean Does NOT Prove\n\nScope note.\n",
        )
        _write(cm, "| C1 | #L5 |\n")
        errs_sub = check_claim_map.check_claim_map(cm, ms)
        self.assertTrue(any("missing mandatory 'Plain-Language Executive Summary'" in e for e in errs_sub), errs_sub)

        # Summary placed after Abstract must fail
        _write(
            ms,
            "# Title\n\n"
            "## Abstract\n\nAbstract text.\n\n"
            "## Plain-Language Executive Summary\n\n"
            f"{self._plain_summary(260)}\n\n"
            "## What Lean Does NOT Prove\n\nScope note.\n",
        )
        _write(cm, "| C1 | #L5 |\n")
        errs_order = check_claim_map.check_claim_map(cm, ms)
        self.assertTrue(any("immediately before 'Abstract'" in e for e in errs_order), errs_order)

        # Word count outside 250-400 words must fail
        for bad_count in (40, 450):
            _write(
                ms,
                "# Title\n\n"
                "## Plain-Language Executive Summary\n\n"
                f"{self._plain_summary(bad_count)}\n\n"
                "## Abstract\n\nAbstract text.\n\n"
                "## What Lean Does NOT Prove\n\nScope note.\n",
            )
            _write(cm, "| C1 | #L5 |\n")
            errs_wc = check_claim_map.check_claim_map(cm, ms)
            self.assertTrue(any("outside required 250-400 word range" in e for e in errs_wc), (bad_count, errs_wc))

        # Duplicate summary headings must not pool word counts across sections
        _write(
            ms,
            "# Title\n\n"
            "## Plain-Language Executive Summary\n\n"
            f"{self._plain_summary(10)}\n\n"
            "## Abstract\n\nAbstract text.\n\n"
            "## Plain-Language Executive Summary\n\n"
            f"{self._plain_summary(260)}\n\n"
            "## What Lean Does NOT Prove\n\nScope note.\n",
        )
        _write(cm, "| C1 | #L5 |\n")
        errs_dup = check_claim_map.check_claim_map(cm, ms)
        self.assertTrue(any("duplicate 'Plain-Language Executive Summary'" in e for e in errs_dup), errs_dup)
        self.assertTrue(any("outside required 250-400 word range" in e for e in errs_dup), errs_dup)

    def test_issue_refs_pass_rung_only_fails_and_emdash_slug(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-cm-reg-")
        self.addCleanup(shutil.rmtree, tmp, True)
        ms = os.path.join(tmp, "manuscript.md")
        cm = os.path.join(tmp, "CLAIM_MAP.md")

        cpp_title = "Cert" + "ified Programs and Proofs (CPP 2020)"
        _write(
            ms,
            "# Title\n\n"
            "## Plain-Language Executive Summary\n\n"
            f"{self._plain_summary(260)}\n\n"
            "## A — B\n\n"
            "## C / D\n\n"
            "## What Lean Does NOT Prove\n\n"
            f"Cites {cpp_title}.\n",
        )

        # (a) Back-ticked `#248` / `#244` issue refs pass, and (c) em-dash `## A — B` resolves `#a--b`
        _write(
            cm,
            "# Claim Map\n\n"
            "| ID | Claim | Ref |\n"
            "| --- | --- | --- |\n"
            "| C1 | Upstream `#248` and `#244` confirmed | [Section A — B](#a--b) |\n"
            "| C2 | Slash heading check | [C / D](manuscript.md#c--d) |\n",
        )
        self.assertEqual(check_claim_map.check_claim_map(cm, ms), [])
        self.assertEqual(check_claim_map.heading_to_slug("A — B"), "a--b")
        self.assertEqual(check_claim_map.heading_to_slug("C / D"), "c--d")

        # Collapsed single hyphen `#a-b` must fail for `## A — B`
        _write(cm, "| C1 | Wrong collapsed slug | [Wrong](#a-b) |\n")
        errs_slug = check_claim_map.check_claim_map(cm, ms)
        self.assertTrue(any("#a-b not found" in e for e in errs_slug), errs_slug)

        # (b) Rung-only map containing only `L1` + `L2` (and Claim Level L1-L4) MUST FAIL
        _write(
            cm,
            "# Claim Map\n\n"
            "| ID | Claim | Claim Level (L1-L4) |\n"
            "| --- | --- | --- |\n"
            "| C1 | Issue `#248` and `#244` | `L1` + `L2` |\n",
        )
        errs_rung = check_claim_map.check_claim_map(cm, ms)
        self.assertTrue(
            any("no manuscript references found" in e for e in errs_rung),
            f"Expected rung-only map to fail with no manuscript references, got: {errs_rung}",
        )


class PrePrCheckTests(unittest.TestCase):
    def _init_git_repo(self, path: str) -> list[str]:
        """Create a git repo with two DCO-signed commits and return [sha1, sha2]."""
        def git(*args: str) -> str:
            proc = subprocess.run(
                ["git", "-C", path, *args],
                capture_output=True, text=True, check=True,
            )
            return proc.stdout.strip()

        git("init", "-b", "feature")
        git("config", "user.name", "Test User")
        git("config", "user.email", "test@example.com")
        _write(os.path.join(path, "README.md"), "# Commit 1\n")
        git("add", "README.md")
        git("commit", "-s", "-m", "chore: commit 1")
        sha1 = git("rev-parse", "HEAD")

        _write(os.path.join(path, "README.md"), "# Commit 2\n")
        git("add", "README.md")
        git("commit", "-s", "-m", "chore: commit 2")
        sha2 = git("rev-parse", "HEAD")
        return [sha1, sha2]

    def test_review_receipt_validation_and_runner(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-prepr-")
        self.addCleanup(shutil.rmtree, tmp, True)
        _write(os.path.join(tmp, "README.md"), "# Clean Demo\n")

        good_receipt = os.path.join(tmp, "good_receipt.json")
        _write(good_receipt, json.dumps({
            "schema": 1,
            "reviewed_commit": "a1b2c3d4",
            "builder_family": "google-gemini",
            "reviewer_family": "anthropic-claude",
            "fresh_context": True,
            "verdict": "ACCEPT",
            "open_blockers": 0,
            "open_majors": 0,
        }))
        ok, errs = pre_pr_check.validate_review_receipt(good_receipt)
        self.assertTrue(ok, errs)

        # Alternate accepted verdicts also pass
        for alt_verdict in ("ACCEPT-FOR-PUSH", "ACCEPT-AS-TECHNICAL-NOTE-DRAFT"):
            alt_path = os.path.join(tmp, f"{alt_verdict}.json")
            _write(alt_path, json.dumps({
                "reviewed_commit": "a1b2c3d4",
                "builder_family": "google",
                "reviewer_family": "anthropic",
                "fresh_context": True,
                "verdict": alt_verdict,
                "open_blockers": 0,
                "open_majors": 0,
            }))
            ok_alt, errs_alt = pre_pr_check.validate_review_receipt(alt_path)
            self.assertTrue(ok_alt, errs_alt)

        # Normalized same-family violations (e.g. "anthropic" vs "anthropic-claude")
        for b_fam, r_fam in (
            ("anthropic", "anthropic-claude"),
            ("google", "gemini-2.5-pro"),
            ("openai", "codex"),
            ("gpt-5", "openai-codex"),
            ("google-gemini", "Google-Gemini"),
        ):
            same_path = os.path.join(tmp, f"same_{b_fam}_{r_fam}.json")
            _write(same_path, json.dumps({
                "reviewed_commit": "a1b2c3d4",
                "builder_family": b_fam,
                "reviewer_family": r_fam,
                "fresh_context": True,
                "verdict": "ACCEPT",
                "open_blockers": 0,
                "open_majors": 0,
            }))
            ok_s, errs_s = pre_pr_check.validate_review_receipt(same_path)
            self.assertFalse(ok_s, f"Expected same-family rejection for {b_fam!r} vs {r_fam!r}")
            self.assertTrue(any("cross-family violation" in e for e in errs_s), errs_s)

        # Missing required fields (verdict, fresh_context, reviewed_commit) MUST FAIL
        missing_fields = os.path.join(tmp, "missing_fields.json")
        _write(missing_fields, json.dumps({
            "builder_family": "google-gemini",
            "reviewer_family": "anthropic-claude",
            "open_blockers": 0,
            "open_majors": 0,
        }))
        ok_m, errs_m = pre_pr_check.validate_review_receipt(missing_fields)
        self.assertFalse(ok_m)
        self.assertTrue(any("verdict" in e for e in errs_m), errs_m)
        self.assertTrue(any("fresh_context" in e for e in errs_m), errs_m)
        self.assertTrue(any("reviewed_commit" in e for e in errs_m), errs_m)

        # fresh_context == False or non-accepted verdict or open_majors == 1 MUST FAIL
        bad_vals = os.path.join(tmp, "bad_vals.json")
        _write(bad_vals, json.dumps({
            "reviewed_commit": "a1b2c3d4",
            "builder_family": "google-gemini",
            "reviewer_family": "anthropic-claude",
            "fresh_context": False,
            "verdict": "REVISE-BEFORE-PUSH",
            "open_blockers": 0,
            "open_majors": 1,
        }))
        ok_b, errs_b = pre_pr_check.validate_review_receipt(bad_vals)
        self.assertFalse(ok_b)
        self.assertTrue(any("fresh_context" in e for e in errs_b), errs_b)
        self.assertTrue(any("verdict" in e for e in errs_b), errs_b)
        self.assertTrue(any("open_majors" in e for e in errs_b), errs_b)

        buf_out, buf_err = io.StringIO(), io.StringIO()
        with redirect_stdout(buf_out), redirect_stderr(buf_err):
            rc = pre_pr_check.main(["--root", tmp, "--skip-dco", "--review-receipt", good_receipt])
        self.assertEqual(rc, 0, buf_out.getvalue() + buf_err.getvalue())

    def test_review_receipt_schema2_lanes_and_rederivation(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-receipt2-")
        self.addCleanup(shutil.rmtree, tmp, True)

        base = {
            "schema": 2,
            "reviewed_commit": "a1b2c3d4",
            "builder_family": "google-gemini",
            "reviewer_family": "anthropic-claude",
            "fresh_context": True,
            "lanes": {
                "R-A": {"verdict": "CLEAR", "open_blockers": 0, "open_majors": 0},
                "R-B": {"verdict": "CLEAR", "controls": {"C2": "NOT-CLEARED", "C3": "FLAGGED"}},
                "R-0": {"rederived": True, "route": "energy argument", "agrees": True,
                        "negation_attempted": True, "counterexample_found": False},
            },
            "first_unjustified_step": "assumes slot width > 0 is enforced by the input parser",
            "controls_rerun": ["C2"],
            "review_passes": 3,
            "new_findings_last_pass": 0,
            "saturation": "NOT_REACHED",
            "verdict": "ACCEPT",
            "open_blockers": 0,
            "open_majors": 0,
        }

        def check(mutate=None):
            data = json.loads(json.dumps(base))
            if mutate:
                mutate(data)
            path = os.path.join(tmp, "receipt.json")
            _write(path, json.dumps(data))
            return pre_pr_check.validate_review_receipt(path)

        ok, errs = check()
        self.assertTrue(ok, errs)

        cases = (
            (lambda d: d.pop("first_unjustified_step"), "first_unjustified_step"),
            (lambda d: d["lanes"].pop("R-A"), "R-A"),
            (lambda d: d["lanes"].pop("R-0"), "R-0"),
            (lambda d: d["lanes"].update({"R-0": None}), "lane R-0 must be an object"),
            (lambda d: d["lanes"]["R-0"].update(controls={"C2": "FALSELY-CLEARED"}), "FALSELY-CLEARED"),
            (lambda d: d["lanes"]["R-0"].update(negation_attempted=False), "negation_attempted"),
            (lambda d: d["lanes"]["R-0"].update(counterexample_found="false"), "counterexample_found"),
            (lambda d: d["lanes"]["R-B"].update(verdict="CONCERN"), "R-B verdict"),
            (lambda d: d["lanes"]["R-0"].update(agrees=False), "agrees"),
            (lambda d: d["lanes"]["R-0"].update(counterexample_found=True), "counterexample_found"),
            (lambda d: d["lanes"]["R-B"]["controls"].update(C2="FALSELY-CLEARED"), "FALSELY-CLEARED"),
            (lambda d: d["lanes"].update({"R-Z": {"verdict": "CLEAR"}}), "unknown lane"),
            (lambda d: d.update(saturation="MAYBE"), "saturation"),
            (lambda d: d.update(review_passes=-1), "review_passes"),
            (lambda d: d.pop("lanes"), "lanes"),
            (lambda d: d.update(schema=3), "unsupported receipt 'schema'"),
            (lambda d: d.update(schema="2"), "unsupported receipt 'schema'"),
        )
        for mutate, needle in cases:
            ok_c, errs_c = check(mutate)
            self.assertFalse(ok_c, f"Expected schema-2 failure for {needle!r}")
            self.assertTrue(any(needle in e for e in errs_c), (needle, errs_c))

        # Schema 1 receipts (and receipts without a schema key) stay valid without schema-2 fields.
        ok_s1, errs_s1 = check(lambda d: (d.update(schema=1), d.pop("lanes"), d.pop("first_unjustified_step")))
        self.assertTrue(ok_s1, errs_s1)

    def test_review_receipt_staleness_and_dco_base_handling(self):
        tmp = tempfile.mkdtemp(prefix="floodlean-git-prepr-")
        self.addCleanup(shutil.rmtree, tmp, True)
        sha1, sha2 = self._init_git_repo(tmp)

        # Default check_dco on repo without main / origin/main -> SKIP (not PASS!)
        status, msg = pre_pr_check.check_dco(tmp)
        self.assertEqual(status, "SKIP", msg)
        buf_out, buf_err = io.StringIO(), io.StringIO()
        with redirect_stdout(buf_out), redirect_stderr(buf_err):
            rc = pre_pr_check.main(["--root", tmp])
        self.assertEqual(rc, 0, buf_out.getvalue() + buf_err.getvalue())
        self.assertIn("[SKIP] 2. dco:", buf_out.getvalue())

        # Explicit unresolved --base MUST FAIL
        status_bad, msg_bad = pre_pr_check.check_dco(tmp, "no-such-base-ref")
        self.assertEqual(status_bad, "FAIL", msg_bad)
        buf_out2, buf_err2 = io.StringIO(), io.StringIO()
        with redirect_stdout(buf_out2), redirect_stderr(buf_err2):
            rc2 = pre_pr_check.main(["--root", tmp, "--base", "no-such-base-ref"])
        self.assertEqual(rc2, 1)
        self.assertIn("[FAIL] 2. dco:", buf_err2.getvalue())

        # Stale reviewed_commit (sha1 when HEAD is sha2) MUST FAIL
        stale_receipt = os.path.join(tmp, "stale.json")
        _write(stale_receipt, json.dumps({
            "reviewed_commit": sha1[:8],
            "builder_family": "google",
            "reviewer_family": "anthropic",
            "fresh_context": True,
            "verdict": "ACCEPT",
            "open_blockers": 0,
            "open_majors": 0,
        }))
        ok_stale, errs_stale = pre_pr_check.validate_review_receipt(stale_receipt, root=tmp)
        self.assertFalse(ok_stale)
        self.assertTrue(any("stale reviewed_commit" in e for e in errs_stale), errs_stale)

        # Matching HEAD prefix (sha2[:8]) PASSES
        fresh_receipt = os.path.join(tmp, "fresh.json")
        _write(fresh_receipt, json.dumps({
            "reviewed_commit": sha2[:8],
            "builder_family": "google",
            "reviewer_family": "anthropic",
            "fresh_context": True,
            "verdict": "ACCEPT",
            "open_blockers": 0,
            "open_majors": 0,
        }))
        ok_fresh, errs_fresh = pre_pr_check.validate_review_receipt(fresh_receipt, root=tmp)
        self.assertTrue(ok_fresh, errs_fresh)

        # Explicit --base=sha1 allows a PR commit in sha1..HEAD (e.g. sha2 after a commit sha3)
        _write(os.path.join(tmp, "README.md"), "# Commit 3\n")
        subprocess.run(["git", "-C", tmp, "add", "README.md"], check=True, capture_output=True)
        subprocess.run(["git", "-C", tmp, "commit", "-s", "-m", "chore: commit 3"], check=True, capture_output=True)
        ok_pr, errs_pr = pre_pr_check.validate_review_receipt(fresh_receipt, root=tmp, base_ref=sha1)
        self.assertTrue(ok_pr, errs_pr)
        # Meanwhile sha1 (at base, not in sha1..HEAD) still fails
        ok_old_base, _ = pre_pr_check.validate_review_receipt(stale_receipt, root=tmp, base_ref=sha1)
        self.assertFalse(ok_old_base)


if __name__ == "__main__":
    unittest.main()
