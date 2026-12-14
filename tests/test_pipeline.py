"""FloodLean pipeline verification test suite.

Run with:
  python -m pytest tests/test_pipeline.py -v
  python -m unittest discover -s tests -v
"""

from __future__ import annotations

import datetime as dt
import json
import os
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS = os.path.join(REPO, "scripts")
if SCRIPTS not in sys.path:
    sys.path.insert(0, SCRIPTS)

import build_claims           # noqa: E402
import build_portal_manifest  # noqa: E402
import gate_certificate       # noqa: E402
import leak_scan              # noqa: E402
import lint_docs              # noqa: E402
import registry_lib as lib    # noqa: E402
import submit                 # noqa: E402
import validate_registry      # noqa: E402
import verify_citations       # noqa: E402

STAMP = "2026-12-08T12:00:00Z"


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="\n") as handle:
        handle.write(text)


def write_json(path, data):
    write(path, json.dumps(data, indent=2) + "\n")


def item(item_id, **extra):
    record = {
        "schema": 1,
        "id": item_id,
        "kind": item_id.split("-")[0],
        "title": "Title " + item_id,
        "summary": "Summary of " + item_id,
        "owner": "tester",
        "created": "2026-12-08",
        "visibility": "public",
        "uses": [],
    }
    record.update(extra)
    return record


def event(item_id, number, etype="note", **extra):
    record = {
        "schema": 1,
        "event_id": "20261208T%06dZ-tester-%08x" % (number % 240000, number),
        "item": item_id,
        "type": etype,
        "agent": "tester",
        "task": "t",
        "ts": "2026-12-08T%02d:%02d:%02dZ" % (number // 3600 % 24, number // 60 % 60, number % 60),
        "summary": "Event %d" % number,
    }
    record.update(extra)
    return record


def gate_log(domain="domains/swmm", mode="bubblewrap", ok=True, steps=lib.GATE_STEPS,
             tree="0" * 64, theorems=("FloodLeanSwmm.X.one", "FloodLeanSwmm.X.two"),
             exported=None, paranoid=True, commit="a" * 40, source="git-archive",
             okay=True, gate_version=2):
    lines = ["[meta] host=github-actions-ubuntu-24.04 job=42 cpus=4"]
    if commit is not None and source is not None:
        lines.append("[meta] commit=%s source=%s archive_sha256=%s" % (commit, source, "b" * 64))
    lines.append("")
    for step in steps:
        lines.append("== %s step" % step)
        if step == "1b/7":
            if domain:
                lines.append("DOMAIN=" + domain)
            lines += [
                "FORMAL_TREE_SHA256=" + tree,
                "COMPARATOR_THEOREMS_SHA256=" + lib.theorem_list_sha256(theorems),
                "COMPARATOR_THEOREMS=" + " ".join(theorems),
                "GATE_SH_VERSION=%d" % gate_version,
            ]
        if step == "7/7":
            lines.append("[sandbox] mode=%s bwrap=/usr/bin/bwrap rebuilt=1" % mode)
            names = list(theorems if exported is None else exported) + ["propext"]
            lines.append("Exporting #[%s] from Solution" % ", ".join(names))
            if paranoid:
                lines.append("Lean paranoid kernel accepts the solution")
            if okay:
                lines.append("Your solution is okay!")
                lines.append("")
    if ok:
        lines.append("FORMAL_TREE_SHA256_FINAL=" + tree)
    lines.append("GATE PASS" if ok else "GATE FAIL: audit")
    lines.append("[timing] host=github-actions-ubuntu-24.04 total_ms=1 exit_code=%d" % (0 if ok else 1))
    return "\n".join(lines) + "\n"


class SyntheticRepo:
    def __init__(self, test, items=()):
        self.root = tempfile.mkdtemp(prefix="floodlean-test-")
        test.addCleanup(shutil.rmtree, self.root, True)
        os.makedirs(os.path.join(self.root, "registry", "items"))
        self.write("docs/notes.md", "# Notes\n\nClean scope statement.\n")
        self.write("gate/gate.sh", "#!/usr/bin/env bash\n")
        self.write("domains/swmm/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        self.write("domains/swmm/lakefile.toml", 'name = "FloodLeanSwmm"\n')
        self.write("domains/swmm/comparator.json", json.dumps({
            "theorem_names": ["FloodLeanSwmm.X.one", "FloodLeanSwmm.X.two"],
        }))
        self.write("domains/swmm/FloodLeanSwmm/X.lean", "theorem one : True := trivial\n")
        self.write("domains/other/lean-toolchain", "leanprover/lean4:v4.36.0\n")
        self.write("domains/other/lakefile.toml", 'name = "FloodLeanOther"\n')
        self.write("domains/other/comparator.json", json.dumps({
            "theorem_names": ["FloodLeanOther.Y.one"],
        }))
        self.write("domains/other/FloodLeanOther/Y.lean", "theorem one : True := trivial\n")
        for record in items:
            self.add(record)

    def path(self, rel):
        return os.path.join(self.root, rel)

    def write(self, rel, text):
        write(self.path(rel), text)

    def add(self, record):
        write_json(self.path("registry/items/%s.json" % record["id"]), record)

    def add_event(self, record):
        write_json(self.path("registry/events/%s/%s.json" % (record["item"], record["event_id"])), record)

    def load(self):
        return lib.load_registry(self.root)

    def derive(self, item_id, now=STAMP):
        reg = self.load()
        assert not reg.issues.errors, reg.issues.errors
        return lib.derive_item(reg, item_id, now, lib.domain_tree_hashes(self.root))


class SchemaAndDerivationTests(unittest.TestCase):
    def errors(self, repo):
        return "\n".join(repo.load().issues.errors)

    def test_derived_keys_rejected(self):
        for key, value in (("status", "accepted"), ("provenance", "derived"),
                           ("kernel_verified", True), ("review", "pass"),
                           ("lean_status", "kernel-verified")):
            repo = SyntheticRepo(self, [item("thm-aaa", **{key: value})])
            self.assertIn("derived key '%s'" % key, self.errors(repo))

    def test_gate_results_cannot_be_requested(self):
        repo = SyntheticRepo(self, [item("thm-aaa")])
        repo.add_event(event("thm-aaa", 1, "request-status", evidence=["docs/notes.md"],
                             requested_lean="kernel-verified"))
        repo.add_event(event("thm-aaa", 2, "request-status", evidence=["docs/notes.md"],
                             requested_status="accepted"))
        found = self.errors(repo)
        self.assertIn("verification receipts", found)
        self.assertIn("anything higher is derived", found)

    def test_uses_cycle_and_path_escapes_rejected(self):
        repo = SyntheticRepo(self, [
            item("thm-aaa", uses=["thm-bbb"]),
            item("thm-bbb", uses=["thm-aaa"]),
        ])
        self.assertIn("'uses' has a cycle", self.errors(repo))
        for bad in ("../escape", "/etc/passwd", "docs\\notes.md", ".git/config"):
            repo2 = SyntheticRepo(self, [item("thm-aaa", evidence=[bad])])
            self.assertTrue(self.errors(repo2), bad)

    def test_submit_and_supersedes_protection(self):
        repo = SyntheticRepo(self, [item("find-aaa")])
        rc = submit.main([
            "--root", repo.root, "--item", "find-aaa", "--type", "request-status",
            "--agent", "agent-a", "--task", "t1", "--summary", "Reproduced locally",
            "--evidence", "docs/notes.md", "--requested-status", "evidenced",
        ])
        self.assertEqual(rc, 0)
        blocker = event("find-aaa", 2, "block", agent="agent-a")
        repo.add_event(blocker)
        # Different agent cannot cancel block via supersedes
        repo.add_event(event("find-aaa", 3, "block", agent="agent-b", supersedes=blocker["event_id"]))
        d = repo.derive("find-aaa")
        self.assertEqual(d["status"], "blocked")
        bad_ev = [e for e in d["timeline"] if e["agent"] == "agent-b"][0]
        self.assertIn("supersedes ignored", bad_ev["flags"][0])

    def test_external_ref_canonical_github_url(self):
        repo = SyntheticRepo(self, [item("thm-aaa", external_refs=[{
            "kind": "pr", "repo": "HydroCouple/openswmm.engine", "number": 244,
            "url": "https://github.com/HydroCouple/openswmm.engine/pull/244",
            "role": "fix",
        }])])
        self.assertEqual(self.errors(repo), "")
        bad_repo = SyntheticRepo(self, [item("thm-aaa", external_refs=[{
            "kind": "pr", "repo": "HydroCouple/openswmm.engine", "number": 244,
            "url": "https://github.com/HydroCouple/openswmm.engine/pull/999",
        }])])
        self.assertIn("must equal", self.errors(bad_repo))


class DomainHashIsolationAndGateTests(unittest.TestCase):
    def test_per_domain_hash_isolation(self):
        repo = SyntheticRepo(self, [
            item("thm-swmm-one", lean={
                "domain": "domains/swmm", "claim_level": "L1",
                "module": "FloodLeanSwmm.X", "declarations": ["FloodLeanSwmm.X.one"],
            }),
            item("thm-other-one", lean={
                "domain": "domains/other", "claim_level": "L1",
                "module": "FloodLeanOther.Y", "declarations": ["FloodLeanOther.Y.one"],
            }),
        ])
        swmm_before = lib.formal_tree_hash(repo.path("domains/swmm"))
        other_before = lib.formal_tree_hash(repo.path("domains/other"))

        # Emit Tier A verification receipt for domains/swmm
        repo.write("gate-swmm.out", gate_log(domain="domains/swmm", tree=swmm_before))
        gate_certificate.write_certificate(
            repo.root, repo.path("domains/swmm"), repo.path("gate-swmm.out"),
            "a" * 40, False, domain="domains/swmm", tier="A",
            now=dt.datetime(2026, 12, 8, 1, 0, 0, tzinfo=dt.timezone.utc),
        )
        self.assertEqual(repo.derive("thm-swmm-one")["lean_status"], "kernel-verified")
        self.assertEqual(repo.derive("thm-other-one")["lean_status"], "none")

        # Editing gate/gate.sh OR domains/other MUST NOT change domains/swmm's hash or status!
        repo.write("gate/gate.sh", "#!/usr/bin/env bash\n# updated gate script\n")
        repo.write("domains/other/FloodLeanOther/Y.lean", "theorem one : True := by trivial\n")
        self.assertEqual(lib.formal_tree_hash(repo.path("domains/swmm")), swmm_before)
        self.assertNotEqual(lib.formal_tree_hash(repo.path("domains/other")), other_before)
        self.assertEqual(repo.derive("thm-swmm-one")["lean_status"], "kernel-verified")

        # Editing domains/swmm by 1 byte immediately marks thm-swmm-one stale!
        repo.write("domains/swmm/FloodLeanSwmm/X.lean", "theorem one : True := trivial \n")
        self.assertEqual(repo.derive("thm-swmm-one")["lean_status"], "stale")

    def test_unsandboxed_and_non_paranoid_do_not_verify(self):
        repo = SyntheticRepo(self, [
            item("thm-swmm-one", lean={
                "domain": "domains/swmm", "module": "FloodLeanSwmm.X",
                "declarations": ["FloodLeanSwmm.X.one"],
            }),
        ])
        tree = lib.formal_tree_hash(repo.path("domains/swmm"))
        repo.write("unsandboxed.out", gate_log(domain="domains/swmm", tree=tree, mode="unsandboxed"))
        gate_certificate.write_certificate(
            repo.root, repo.path("domains/swmm"), repo.path("unsandboxed.out"),
            "a" * 40, False, domain="domains/swmm",
            now=dt.datetime(2026, 12, 8, 1, 0, 1, tzinfo=dt.timezone.utc),
        )
        self.assertEqual(repo.derive("thm-swmm-one")["lean_status"], "gate-passed-unsandboxed")


class MarkdownClaimsAndCitationsTests(unittest.TestCase):
    def test_markdown_emit_and_compile_claims(self):
        repo = SyntheticRepo(self, [
            item("thm-swmm-one", lean={
                "domain": "domains/swmm", "module": "FloodLeanSwmm.X",
                "declarations": ["FloodLeanSwmm.X.one"],
            }),
            item("paper-swmm-demo", uses=["thm-swmm-one"], paper={
                "venue": "EMS", "format": "technical-note",
                "manuscript": "papers/demo/manuscript.md",
            }),
        ])
        tree = lib.formal_tree_hash(repo.path("domains/swmm"))
        repo.write("gate.out", gate_log(domain="domains/swmm", tree=tree))
        gate_certificate.write_certificate(
            repo.root, repo.path("domains/swmm"), repo.path("gate.out"),
            "a" * 40, False, domain="domains/swmm", tier="A",
            now=dt.datetime(2026, 12, 8, 1, 0, 0, tzinfo=dt.timezone.utc),
        )
        repo.write("papers/demo/references.bib",
                   '@article{rossman2017,\n  author={Rossman, L.},\n  title={Storm Water Management Model Reference Manual},\n  year={2017},\n  doi={10.1234/example}\n}\n')
        write_json(repo.path("registry/citations/rossman2017.json"), {
            "schema": 1, "bibkey": "rossman2017", "checked": STAMP,
            "identifier": {"type": "doi", "value": "10.1234/example"},
            "claimed": {"title": "storm water management model reference manual", "first_author": "rossman", "year": 2017},
            "found": {"source": "crossref", "title": "Storm Water Management Model Reference Manual", "first_author": "Rossman", "years": [2017]},
            "verdict": "verified", "mismatches": [], "flags": [], "bib_files": ["papers/demo/references.bib"],
            "title_similarity": 1.0,
        })
        repo.write("papers/demo/manuscript.md",
                   "# Demo\n\nTheorem `FloodLeanSwmm.X.one` [@rossman2017] holds.\n\n"
                   "## References\n\n- Rossman (2017). Storm Water Management Model Reference Manual. doi:10.1234/example\n")

        rc = build_claims.main([
            "--root", repo.root, "--paper", "paper-swmm-demo", "--emit-claims",
        ])
        self.assertEqual(rc, 0)
        with open(repo.path("papers/demo/generated/claims_report.json"), encoding="utf-8") as handle:
            report = json.load(handle)
        self.assertEqual(report["theorem_statuses"]["thm-swmm-one"], "kernel-verified")
        self.assertEqual(report["citations_checked"], 1)
        self.assertEqual(report["theorems_checked"], ["FloodLeanSwmm.X.one"])

    def test_verify_citations_mocked_crossref(self):
        repo = SyntheticRepo(self)
        bib = repo.path("papers/demo/references.bib")
        write(bib, '@article{demo2025,\n  author={Doe, Jane},\n  title={Exact Hydraulics},\n  year={2025},\n  doi={10.5555/hydraulics}\n}\n')

        def fake_fetch(url):
            if "api.crossref.org" in url:
                payload = json.dumps({"message": {
                    "title": ["Exact Hydraulics"],
                    "author": [{"family": "Doe", "sequence": "first"}],
                    "issued": {"date-parts": [[2025]]},
                }}).encode("utf-8")
                return 200, payload
            return 404, b""

        rows, problems = verify_citations.verify(
            [bib], repo.path("registry/citations"), repo.root,
            offline=False, fetch=fake_fetch, delay=0.0,
        )
        self.assertEqual(problems, 0)
        self.assertEqual(rows[0][2], "verified")
        # Offline cache hit succeeds
        rows2, problems2 = verify_citations.verify(
            [bib], repo.path("registry/citations"), repo.root, offline=True,
        )
        self.assertEqual(problems2, 0)
        self.assertEqual(rows2[0][2], "verified")


class HygieneAndLiveRepoTests(unittest.TestCase):
    def test_public_terminology_lint_blocks_retired_terms(self):
        bad_word = "CERT" + "IFIED"
        bad_phrase = "Regulatory " + "Solvers"
        forbid1, _ = lint_docs.scan_line("This engine is " + bad_word + " for FEMA.")
        forbid2, _ = lint_docs.scan_line("Verification of " + bad_phrase + ".")
        self.assertTrue(forbid1)
        self.assertTrue(forbid2)
        ok_forbid, _ = lint_docs.scan_line("Label: KERNEL-VERIFIED (EXACT ARITHMETIC), L1 Model-Proved.")
        self.assertEqual(ok_forbid, [])

    def test_live_repository_passes_validation_and_leak_scan(self):
        self.assertEqual(validate_registry.main(["--root", REPO, "--strict-docs", "--quiet"]), 0)
        self.assertEqual(leak_scan.scan_repo(REPO), [])
        # Verify portal manifest compiles cleanly for public audience
        out_dir = tempfile.mkdtemp(prefix="floodlean-portal-")
        self.addCleanup(shutil.rmtree, out_dir, True)
        res = build_portal_manifest.build(REPO, out_dir, timestamp=STAMP, audience="public")
        # 2 public SWMM + 3 public faer_direct_accel + 2 public ep45_flow_roughness + 3 public subgrid_htab_bias items
        # (10 benchmark1d2d items are collaborator visibility)
        self.assertEqual(res["manifest"]["counts"]["items"], 10)


if __name__ == "__main__":
    unittest.main()
