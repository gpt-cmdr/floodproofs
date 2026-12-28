"""FloodLean self-dogfooding regression and meta-invariant tests (Phase A, workstream A1).

Each DF-* test is failing-first: it reproduces a defect found by running FloodLean's own v2.2
lenses against this repository and fails on the pre-fix code. The property tests are
deterministic (seed-pinned) randomized checks of three meta-invariants:

  a. status non-escalation: no event history can make an item kernel-verified (or any gate
     status) without a valid verification receipt, and owner-decision events are inert;
  b. per-domain hash isolation and DOMAIN= normalization: editing one domain never changes
     another domain's FORMAL_TREE_SHA256, and a mismatched or malformed DOMAIN= never slips
     past the receipt validator;
  c. schema-2 review-receipt soundness: same-family review, a missing R-0, FALSELY-CLEARED in
     any lane, SATURATED_HANDOVER + ACCEPT, bare N/A, a missing C8, and a silent downgrade to
     schema 1 under --min-receipt-schema 2 all fail, while benign edits keep a receipt valid.

Run with:
  python -I -B -m unittest discover -s tests -v
"""

from __future__ import annotations

import copy
import datetime as dt
import io
import json
import os
import random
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

import check_claim_map    # noqa: E402
import gate_certificate   # noqa: E402
import leak_scan          # noqa: E402
import lint_docs          # noqa: E402
import pre_pr_check       # noqa: E402
import registry_lib as lib  # noqa: E402
import validate_registry  # noqa: E402

SEED = 20261210
ALL_SCRIPTS = (
    "build_claims.py", "build_portal_manifest.py", "check_claim_map.py", "gate_certificate.py",
    "idea_backlog.py", "leak_scan.py", "lint_docs.py", "pre_pr_check.py", "registry_lib.py",
    "submit.py", "swmm_upstream.py", "validate_registry.py", "verify_citations.py",
)
GATE_STATUSES = {"gate-passed-unsandboxed", "kernel-verified", "stale"}
DRIVE = "G" + ":"  # assembled so the live leak scan never sees a literal drive path here


def write(path, text, newline="\n"):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8", newline=newline) as handle:
        handle.write(text)


def write_json(path, data):
    write(path, json.dumps(data, indent=2) + "\n")


def tmpdir(test, prefix):
    path = tempfile.mkdtemp(prefix=prefix)
    test.addCleanup(shutil.rmtree, path, True)
    return path


def gate_log(domain="domains/swmm", tree="0" * 64, theorems=("FloodLeanSwmm.X.one",),
             mode="bubblewrap", paranoid=True, gate_version=3, ok=True, extra_domain_lines=()):
    """A synthetic gate.sh log in the exact shape registry_lib.parse_gate_log expects."""
    lines = ["[meta] host=github-actions-ubuntu-24.04 job=42 cpus=4",
             "[meta] commit=%s source=git-archive archive_sha256=%s" % ("a" * 40, "b" * 64), ""]
    for step in lib.GATE_STEPS:
        lines.append("== %s step" % step)
        if step == "1b/7":
            if domain is not None:
                lines.append("DOMAIN=" + domain)
            lines.extend(extra_domain_lines)
            lines += [
                "FORMAL_TREE_SHA256=" + tree,
                "COMPARATOR_THEOREMS_SHA256=" + lib.theorem_list_sha256(theorems),
                "COMPARATOR_THEOREMS=" + " ".join(theorems),
                "GATE_SH_VERSION=%d" % gate_version,
            ]
        if step == "7/7":
            lines.append("[sandbox] mode=%s bwrap=/usr/bin/bwrap rebuilt=1" % mode)
            lines.append("Exporting #[%s] from Solution" % ", ".join(list(theorems) + ["propext"]))
            if paranoid:
                lines.append("Lean paranoid kernel accepts the solution")
            lines.append("Your solution is okay!")
            lines.append("")
    if ok:
        lines.append("FORMAL_TREE_SHA256_FINAL=" + tree)
    lines.append("GATE PASS" if ok else "GATE FAIL: audit")
    lines.append("[timing] host=github-actions-ubuntu-24.04 total_ms=1 exit_code=%d" % (0 if ok else 1))
    return "\n".join(lines) + "\n"


class TwoDomainRepo:
    """A throwaway repository with two isolated Lean domains and one theorem item each."""

    def __init__(self, test):
        self.root = tmpdir(test, "floodlean-meta-")
        os.makedirs(self.path("registry/items"))
        for name, lib_name, decl in (("swmm", "FloodLeanSwmm", "X"), ("other", "FloodLeanOther", "Y")):
            self.write("domains/%s/lean-toolchain" % name, "leanprover/lean4:v4.36.0\n")
            self.write("domains/%s/lakefile.toml" % name, 'name = "%s"\n' % lib_name)
            self.write("domains/%s/comparator.json" % name,
                       json.dumps({"theorem_names": ["%s.%s.one" % (lib_name, decl)]}))
            self.write("domains/%s/%s/%s.lean" % (name, lib_name, decl), "theorem one : True := trivial\n")
            write_json(self.path("registry/items/thm-%s-one.json" % name), {
                "schema": 1, "id": "thm-%s-one" % name, "kind": "thm", "title": "T " + name,
                "summary": "S " + name, "owner": "tester", "created": "2026-12-10",
                "visibility": "public", "uses": [],
                "lean": {"domain": "domains/" + name, "claim_level": "L1",
                         "module": "%s.%s" % (lib_name, decl),
                         "declarations": ["%s.%s.one" % (lib_name, decl)]},
            })

    def path(self, rel):
        return os.path.join(self.root, *rel.split("/"))

    def write(self, rel, text):
        write(self.path(rel), text)

    def tree(self, name):
        return lib.formal_tree_hash(self.path("domains/" + name))


# ==========================================================================
# DF-B1: DOMAIN= normalization (gate.sh, runners, registry_lib)
# ==========================================================================

def _find_gnu_bash():
    """A bash with GNU sed/find/sha256sum (Linux, or Git for Windows), else None."""
    candidates = [os.environ.get("FLOODLEAN_TEST_BASH")]
    if os.name == "nt":
        for base in (os.environ.get("ProgramFiles"), os.environ.get("ProgramW6432")):
            if base:
                candidates.append(os.path.join(base, "Git", "bin", "bash.exe"))
    else:
        candidates.append(shutil.which("bash"))
    probe = "sha256sum --version >/dev/null && sed --version >/dev/null && find . -maxdepth 0 -printf '' "
    for cand in candidates:
        if not cand or not os.path.isfile(cand):
            continue
        try:
            r = subprocess.run([cand, "-c", probe], capture_output=True, timeout=30)
        except (OSError, subprocess.SubprocessError):
            continue
        if r.returncode == 0:
            return cand
    return None


def _posix(path):
    return path.replace("\\", "/")


class GateScriptTests(unittest.TestCase):
    """Runs the real gate/gate.sh up to its first Lean call (a stub `lake` that exits 97)."""

    @classmethod
    def setUpClass(cls):
        cls.bash = _find_gnu_bash()

    def setUp(self):
        if self.bash is None:
            self.skipTest("no GNU bash with sed/find/sha256sum available")
        self.root = tmpdir(self, "floodlean-gate-")
        stub_dir = os.path.join(self.root, "stub-bin")
        write(os.path.join(stub_dir, "lake"), "#!/bin/sh\necho STUB-LAKE \"$@\"\nexit 97\n")
        os.chmod(os.path.join(stub_dir, "lake"), 0o755)
        self.stub_dir = stub_dir
        self.make_domain(os.path.join(self.root, "domains", "demo"))

    def make_domain(self, ddir, comparator=None, solution=None, rev="a" * 40):
        files = {
            "lean-toolchain": "leanprover/lean4:v4.36.0\n",
            "lake-manifest.json": json.dumps({"version": "1.3.0", "packagesDir": ".lake/packages",
                                              "packages": [{"url": "https://example.org/mathlib", "type": "git",
                                                            "rev": rev, "name": "mathlib"}]}),
            "lakefile.toml": 'name = "Demo"\n',
            "Demo/Spec/A.lean": "def a : Nat := 1\n",
            "Demo/Proof/A.lean": "theorem t : True := trivial\n",
            "Challenge/A.lean": "theorem t : True := sorry\n",
            "Solution.lean": solution if solution is not None else "module\n\npublic import Demo.Proof.A\n\n/-! root -/\n",
            "comparator.json": comparator if comparator is not None else json.dumps(
                {"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["Demo.t"]}),
            "spec/headline.txt": "Demo.t Demo.B Demo.w\n",
        }
        for rel, text in files.items():
            write(os.path.join(ddir, *rel.split("/")), text)
        sums = []
        for rel in ("Challenge/A.lean", "Demo/Spec/A.lean", "comparator.json", "spec/headline.txt"):
            with open(os.path.join(ddir, *rel.split("/")), "rb") as handle:
                sums.append("%s *%s" % (lib.hashlib.sha256(handle.read()).hexdigest(), rel))
        write(os.path.join(ddir, "spec", "SHA256SUMS.txt"), "\n".join(sums) + "\n")
        return ddir

    def run_gate(self, domain_arg, cwd=None):
        env = dict(os.environ)
        env["PATH"] = _posix(self.stub_dir) + os.pathsep + env.get("PATH", "")
        if os.name == "nt":
            env["PATH"] = self.stub_dir + os.pathsep + env.get("PATH", "")
        env["GATE_PYTHON"] = _posix(sys.executable)
        env["GATE_UNSANDBOXED"] = "1"
        env["GATE_SKIP_CACHE"] = "1"
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        gate = _posix(os.path.join(REPO, "gate", "gate.sh"))
        r = subprocess.run([self.bash, gate, "--domain", domain_arg], cwd=cwd or self.root,
                           capture_output=True, text=True, timeout=120, env=env)
        return r.returncode, r.stdout.replace("\r\n", "\n"), r.stderr.replace("\r\n", "\n")

    def assert_bound(self, out, ddir):
        facts = lib.parse_gate_log(out)
        self.assertEqual(facts["domain"], "domains/demo", out)
        self.assertIsNone(facts["domain_error"])
        self.assertEqual(facts["gate_version"], 3)
        self.assertEqual(facts["theorems"], ["Demo.t"])
        # gate.sh treehash and registry_lib.formal_tree_hash must agree byte for byte.
        self.assertEqual(facts["tree"], lib.formal_tree_hash(ddir))

    def test_relative_and_absolute_domain_normalize_to_canonical_id(self):
        ddir = os.path.join(self.root, "domains", "demo")
        rc, out, err = self.run_gate("domains/demo")
        self.assertEqual(rc, 97, err)  # reached the stub `lake` in step 4
        self.assertIn("\nDOMAIN=domains/demo\n", out)
        self.assert_bound(out, ddir)

        elsewhere = tmpdir(self, "floodlean-cwd-")
        rc, out, err = self.run_gate(_posix(os.path.abspath(ddir)), cwd=elsewhere)
        self.assertEqual(rc, 97, err)
        self.assertIn("\nDOMAIN=domains/demo\n", out)
        self.assertNotIn(_posix(self.root), "\n".join(l for l in out.splitlines() if l.startswith("DOMAIN=")))
        self.assert_bound(out, ddir)
        self.assertIn("Solution.lean: declaration-free import root over Demo", out)

    def test_non_domain_directory_is_rejected(self):
        ddir = self.make_domain(os.path.join(self.root, "packages", "demo"))
        rc, out, err = self.run_gate(_posix(os.path.abspath(ddir)))
        self.assertNotEqual(rc, 0)
        self.assertIn("cannot derive a canonical domain id", err)
        self.assertNotIn("DOMAIN=", out)

    def test_comparator_json_is_parsed_strictly(self):
        ddir = os.path.join(self.root, "domains", "demo")
        for bad in (json.dumps({"challenge_module": "Challenge", "names": ["Demo.t"]}),
                    json.dumps({"theorem_names": []}),
                    '{"theorem_names": ["Demo.t", ]}'):
            self.make_domain(ddir, comparator=bad)
            rc, out, err = self.run_gate("domains/demo")
            self.assertNotEqual(rc, 0, bad)
            self.assertNotEqual(rc, 97, bad)
            self.assertIn("comparator.json", err)
            self.assertNotIn("FORMAL_TREE_SHA256=", out)

    def test_solution_lean_must_be_a_declaration_free_import_root(self):
        ddir = os.path.join(self.root, "domains", "demo")
        for bad in ("module\n\npublic import Demo.Proof.A\n\ntheorem extra : True := trivial\n",
                    "module\n\nimport Mathlib\n",
                    "module\n\npublic import Demo.Proof.A\n\naxiom cheat : False\n",
                    "-- /-\nimport Mathlib\ntheorem sneaky : True := trivial\n-- -/\npublic import Demo.Proof.A\n",
                    "module\npublic import Demo.Proof.A\n/-/- -/\nimport Mathlib\ntheorem sneaky : True := trivial\n-- -/\n",
                    "module\nimport Demo.\u00ab/-\u00bb\n",
                    "/- unclosed block comment\npublic import Demo.Proof.A\n"):
            self.make_domain(ddir, solution=bad)
            rc, _out, err = self.run_gate("domains/demo")
            self.assertNotIn(rc, (0, 97), bad)
            self.assertIn("Solution.lean", err)
        # Valid Lean 4 nested block comments must still pass step 2 (reaching stub lake rc=97).
        nested_ok = "/- outer /- inner -/ still comment -/\nmodule\npublic import Demo.Proof.A\n"
        self.make_domain(ddir, solution=nested_ok)
        rc, out, err = self.run_gate("domains/demo")
        self.assertEqual(rc, 97, out + err)
        self.assertIn("Solution.lean: declaration-free import root over Demo", out)

    def test_unpinned_manifest_fails(self):
        self.make_domain(os.path.join(self.root, "domains", "demo"), rev="main")
        rc, _out, err = self.run_gate("domains/demo")
        self.assertNotIn(rc, (0, 97))
        self.assertIn("not pinned", err)


class RegistryDomainBindingTests(unittest.TestCase):
    def certify(self, repo, log_text, domain, stamp_seconds=0):
        rel = "gate-%d.out" % stamp_seconds
        repo.write(rel, log_text)
        return gate_certificate.write_certificate(
            repo.root, repo.path("domains/swmm"), repo.path(rel), "a" * 40, False, domain=domain, tier="A",
            now=dt.datetime(2026, 12, 10, 1, 0, stamp_seconds, tzinfo=dt.timezone.utc))

    def test_absolute_path_log_normalizes_and_mismatch_fails(self):
        repo = TwoDomainRepo(self)
        tree = repo.tree("swmm")
        legacy = "/tmp/floodlean-tier-a-x1/src/domains/swmm"
        facts = lib.parse_gate_log(gate_log(domain=legacy, tree=tree))
        self.assertEqual(facts["domain"], "domains/swmm")  # was None before DF-B1
        self.assertIsNone(facts["domain_error"])

        self.certify(repo, gate_log(domain=legacy, tree=tree), "domains/swmm")
        reg = lib.load_registry(repo.root)
        self.assertEqual(reg.issues.errors, [])

        with self.assertRaises(ValueError):
            self.certify(repo, gate_log(domain="/tmp/x/src/domains/other", tree=tree), "domains/swmm", 1)

    def test_cert_with_mismatched_or_garbage_log_domain_fails_validation(self):
        repo = TwoDomainRepo(self)
        tree = repo.tree("swmm")
        for idx, log_domain in enumerate(("domains/other", "/scratch/domains/other", "/tmp/x/src/swmm",
                                          "../domains/swmm", "domains/Not Valid")):
            stem = "20261210T0100%02dZ-%s" % (idx, tree[:8])
            log_rel = "registry/certificates/%s.log" % stem
            data = gate_log(domain=log_domain, tree=tree).encode("utf-8")
            os.makedirs(repo.path("registry/certificates"), exist_ok=True)
            with open(repo.path(log_rel), "wb") as handle:
                handle.write(data)
            record = {
                "schema": 1, "created": "2026-12-10T01:00:%02dZ" % idx, "result": "pass", "commit": "a" * 40,
                "dirty": False, "formal_tree_sha256": tree, "toolchain": "leanprover/lean4:v4.36.0",
                "sandbox": "bubblewrap", "paranoid": True, "host": "github-actions-ubuntu-24.04", "job_id": 42,
                "theorems": ["FloodLeanSwmm.X.one"], "log": log_rel, "log_sha256": lib.sha256_lf(data),
                "domain": "domains/swmm", "tier": "A", "paranoid_source": "log",
            }
            issues = lib.Issues()
            lib.validate_certificate(record, stem + ".json", issues, repo.root, stem)
            self.assertTrue(any("domain" in e for e in issues.errors), (log_domain, issues.errors))
            os.remove(repo.path(log_rel))

    def test_v3_log_without_domain_line_fails(self):
        repo = TwoDomainRepo(self)
        tree = repo.tree("swmm")
        with self.assertRaises(ValueError) as ctx:
            self.certify(repo, gate_log(domain=None, tree=tree, gate_version=3), "domains/swmm")
        self.assertIn("DOMAIN=", str(ctx.exception))

    def test_receipt_without_domain_key_cannot_cover_another_domain(self):
        repo = TwoDomainRepo(self)
        reg = lib.load_registry(repo.root)
        record = {"result": "pass", "sandbox": "bubblewrap", "dirty": False, "paranoid": True,
                  "paranoid_source": "log", "formal_tree_sha256": repo.tree("swmm"),
                  "theorems": ["FloodLeanSwmm.X.one"], "log_sha256": "c" * 64}
        reg.certificates = [("c1", record)]
        reg.cert_facts = {"c1": {"domain": "domains/other", "clean_archive": True, "gate_version": 3}}
        status, _, _ = lib.lean_summary(reg, reg.items["thm-swmm-one"], "none", lib.domain_tree_hashes(repo.root))
        self.assertEqual(status, "none")
        reg.cert_facts["c1"]["domain"] = "domains/swmm"
        status, _, _ = lib.lean_summary(reg, reg.items["thm-swmm-one"], "none", lib.domain_tree_hashes(repo.root))
        self.assertEqual(status, "kernel-verified")

    def test_runners_pass_a_repo_relative_domain(self):
        for rel in ("gate/runners/local_bwrap.sh", "gate/runners/docker.sh", ".github/workflows/verify-domain.yml"):
            with open(os.path.join(REPO, *rel.split("/")), encoding="utf-8") as handle:
                text = handle.read()
            calls = [l for l in text.splitlines() if "gate.sh" in l and "--domain" in l and "bash" in l]
            self.assertTrue(calls, rel)
            for line in calls:
                self.assertRegex(line, r"bash gate/gate\.sh --domain \"\$DOMAIN\"", (rel, line))


# ==========================================================================
# DF-M2: Tier A workflow receipt schema == registry certificate schema
# ==========================================================================

class WorkflowReceiptSchemaTests(unittest.TestCase):
    def embedded_receipt_script(self):
        with open(os.path.join(REPO, ".github", "workflows", "verify-domain.yml"), encoding="utf-8") as handle:
            content = handle.read()
        blocks = re.findall(r"python3?\b[^\n]*<<'PY'\r?\n(.*?)\r?\n[ \t]*PY(?:\r?\n|$)", content, re.S)
        receipt = [b for b in blocks if "build_certificate_record" in b]
        self.assertEqual(len(receipt), 1, "exactly one embedded receipt generator expected")
        return textwrap.dedent(receipt[0])

    def test_embedded_workflow_receipt_validates_under_validate_registry(self):
        repo = TwoDomainRepo(self)
        shutil.copytree(SCRIPTS, repo.path("scripts"), ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
        script = os.path.join(repo.root, "receipt.py")
        write(script, self.embedded_receipt_script())
        log_path = repo.path("gate-swmm.log")
        write(log_path, gate_log(domain="domains/swmm", tree=repo.tree("swmm")))
        out_dir = repo.path("tier-a-artifacts/registry-certificate")
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        r = subprocess.run([sys.executable, "-I", "-B", script, log_path, "domains/swmm", "a" * 40, out_dir],
                           cwd=repo.root, capture_output=True, text=True, timeout=120, env=env)
        self.assertEqual(r.returncode, 0, r.stderr)
        names = sorted(os.listdir(out_dir))
        self.assertEqual(len(names), 2, names)
        receipt_json = [n for n in names if n.endswith(".json")][0]
        with open(os.path.join(out_dir, receipt_json), encoding="utf-8") as handle:
            record = json.load(handle)
        self.assertEqual(set(lib.CERT_REQUIRED) - set(record), set())
        self.assertEqual(set(record) - set(lib.CERT_REQUIRED) - set(lib.CERT_OPTIONAL), set())

        os.makedirs(repo.path("registry/certificates"))
        for name in names:
            shutil.copy(os.path.join(out_dir, name), repo.path("registry/certificates/" + name))
        shutil.rmtree(repo.path("scripts"))
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(io.StringIO()):
            rc = validate_registry.main(["--root", repo.root, "--strict-docs"])
        self.assertEqual(rc, 0, out.getvalue())
        self.assertIn("1 receipts", out.getvalue())
        reg = lib.load_registry(repo.root)
        derived = lib.derive_item(reg, "thm-swmm-one", "2026-12-10T12:00:00Z", lib.domain_tree_hashes(repo.root))
        self.assertEqual(derived["lean_status"], "kernel-verified")
        derived_other = lib.derive_item(reg, "thm-other-one", "2026-12-10T12:00:00Z",
                                        lib.domain_tree_hashes(repo.root))
        self.assertEqual(derived_other["lean_status"], "none")


# ==========================================================================
# DF-M3 / DF-M4: python -I -B everywhere, CI coverage
# ==========================================================================

class IsolatedModeAndCiTests(unittest.TestCase):
    def test_all_eleven_scripts_run_under_python_isolated_mode(self):
        found = sorted(n for n in os.listdir(SCRIPTS) if n.endswith(".py"))
        self.assertEqual(found, sorted(ALL_SCRIPTS))
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        cwd = tmpdir(self, "floodlean-cwd-")  # a foreign cwd: nothing may resolve via the current directory
        for name in ALL_SCRIPTS:
            r = subprocess.run([sys.executable, "-I", "-B", os.path.join(SCRIPTS, name), "--help"],
                               cwd=cwd, capture_output=True, text=True, timeout=120, env=env)
            self.assertEqual(r.returncode, 0, "%s: %s" % (name, r.stderr))
            self.assertNotIn("ModuleNotFoundError", r.stderr, name)
        self.assertFalse(os.path.isdir(os.path.join(SCRIPTS, "__pycache__")))

    def test_ci_runs_pre_pr_check_over_the_full_range(self):
        with open(os.path.join(REPO, ".github", "workflows", "ci.yml"), encoding="utf-8") as handle:
            ci = handle.read()
        self.assertIn("python -I -B scripts/pre_pr_check.py --root . --base", ci)
        self.assertIn("github.event.pull_request.base.sha", ci)
        self.assertIn("github.event.before", ci)
        self.assertIn("python -I -B -m unittest discover -s tests", ci)
        self.assertIn("scripts/check_claim_map.py", ci)
        self.assertIn("scripts/verify_citations.py --root . --offline", ci)
        self.assertNotIn("RANGE=\"HEAD~1..HEAD\"", ci)


# ==========================================================================
# DF-B3 / DF-M5 / DF-M6: guardrail enforcement and scanner blind spots
# ==========================================================================

def valid_receipt():
    return {
        "schema": 2,
        "reviewed_commit": "a1b2c3d4",
        "builder_family": "google-gemini-3",
        "reviewer_family": "anthropic-claude",
        "fresh_context": True,
        "lanes": {
            "R-A": {"verdict": "CLEAR", "open_blockers": 0, "open_majors": 0},
            "R-E": {"verdict": "CLEAR", "controls": {"C1": "FLAGGED", "C8": "NOT-CLEARED"}},
            "R-0": {"rederived": True, "route": "energy argument", "agrees": True,
                    "negation_attempted": True, "counterexample_found": False},
        },
        "controls": {"C3": "N/A: no dry-bed path in this change"},
        "first_unjustified_step": "assumes the growth cap holds between steps",
        "controls_rerun": ["C8"],
        "review_passes": 2,
        "new_findings_last_pass": 0,
        "saturation": "NOT_REACHED",
        "verdict": "ACCEPT",
        "open_blockers": 0,
        "open_majors": 0,
    }


class ReceiptChecker:
    def __init__(self, test):
        self.dir = tmpdir(test, "floodlean-receipt-")
        self.n = 0

    def __call__(self, data, **kwargs):
        self.n += 1
        path = os.path.join(self.dir, "r%d.json" % self.n)
        write(path, json.dumps(data))
        return pre_pr_check.validate_review_receipt(path, **kwargs)


class GuardrailEnforcementTests(unittest.TestCase):
    def test_min_receipt_schema_blocks_silent_downgrade(self):
        check = ReceiptChecker(self)
        ok, errs = check(valid_receipt(), min_schema=2, require_c8=True)
        self.assertTrue(ok, errs)
        no_schema = valid_receipt()
        del no_schema["schema"]
        self.assertTrue(check(no_schema)[0])  # legacy default stays schema 1
        ok, errs = check(no_schema, min_schema=2)
        self.assertFalse(ok)
        self.assertTrue(any("silent downgrade" in e for e in errs), errs)
        self.assertFalse(check(dict(valid_receipt(), schema=1), min_schema=2)[0])

    def test_c8_is_required_on_r_e_and_with_require_c8(self):
        check = ReceiptChecker(self)
        r = valid_receipt()
        del r["lanes"]["R-E"]["controls"]["C8"]
        ok, errs = check(r)
        self.assertFalse(ok)
        self.assertTrue(any("C8" in e for e in errs), errs)
        r = valid_receipt()
        del r["lanes"]["R-E"]
        self.assertTrue(check(r)[0])
        ok, errs = check(r, require_c8=True)
        self.assertFalse(ok)
        r["controls"]["C8"] = "N/A: tooling change, no timestep path"
        self.assertTrue(check(r, require_c8=True)[0])

    def test_na_saturation_and_codenames(self):
        check = ReceiptChecker(self)
        for bad in ("N/A", "n/a", "N/ABSOLUTELY", "N/A: FALSELY-CLEARED", "N/A:   "):
            r = valid_receipt()
            r["controls"]["C3"] = bad
            self.assertFalse(check(r)[0], bad)
        r = valid_receipt()
        r["saturation"] = "SATURATED_HANDOVER"
        ok, errs = check(r)
        self.assertFalse(ok)
        self.assertTrue(any("SATURATED_HANDOVER" in e for e in errs), errs)
        for builder, reviewer in (("fable", "claude"), ("mythos", "anthropic"), ("neon", "gemini"),
                                  ("carbon", "google"), ("Claude Fable 5.2", "opus")):
            self.assertEqual(pre_pr_check.canonical_model_family(builder),
                             pre_pr_check.canonical_model_family(reviewer), (builder, reviewer))
            r = valid_receipt()
            r["builder_family"], r["reviewer_family"] = builder, reviewer
            self.assertFalse(check(r)[0], (builder, reviewer))

    def test_lean_header_linter_enforces_new_domains_and_waives_legacy_by_name(self):
        root = tmpdir(self, "floodlean-headers-")
        ledger = ("/-! Abstraction & Placeholder Ledger - demo\n"
                  "| Item | Kind | Source pointer | Paired L2 boundary probe |\n"
                  "| --- | --- | --- | --- |\n"
                  "| `cd` | abstract-input | `src/x.c:10` | `probe_cd_sweep` |\n-/\n")
        plan = "/-! Proof plan\nStrategy: x\nfirst_unjustified_step: lemma b assumes L > 0. -/\n"
        for name in ("swmm", "newpack"):
            write(os.path.join(root, "domains", name, "lakefile.toml"), 'name = "P"\n')
            write(os.path.join(root, "domains", name, "P", "Spec", "A.lean"), "def a := 1\n")
            write(os.path.join(root, "domains", name, "P", "Proof", "A.lean"), "theorem t : True := trivial\n")
        errors, checked, waived = pre_pr_check.check_lean_headers(root)
        self.assertEqual(waived, ["domains/swmm"])
        self.assertEqual(checked, ["domains/newpack"])
        self.assertEqual(len(errors), 2, errors)

        write(os.path.join(root, "domains", "newpack", "P", "Spec", "A.lean"), ledger + "def a := 1\n")
        write(os.path.join(root, "domains", "newpack", "P", "Proof", "A.lean"), plan + "theorem t : True := trivial\n")
        self.assertEqual(pre_pr_check.check_lean_headers(root)[0], [])

        write(os.path.join(root, "domains", "newpack", "P", "Spec", "A.lean"),
              ledger.replace("`probe_cd_sweep`", "") + "def a := 1\n")
        errors = pre_pr_check.check_lean_headers(root)[0]
        self.assertTrue(any("empty paired-L2-probe" in e for e in errors), errors)

        # Audit 27 M3: empty ledger table (0 data rows) and empty/delimiter first_unjustified_step fail.
        write(os.path.join(root, "domains", "newpack", "P", "Spec", "A.lean"),
              "/-! Abstraction & Placeholder Ledger -/\ndef a := 1\n")
        write(os.path.join(root, "domains", "newpack", "P", "Proof", "A.lean"),
              "/-! first_unjustified_step: -/\ntheorem t : True := trivial\n")
        errors = pre_pr_check.check_lean_headers(root)[0]
        self.assertTrue(any("0 data rows" in e for e in errors), errors)
        self.assertTrue(any("first_unjustified_step" in e for e in errors), errors)
        write(os.path.join(root, "domains", "newpack", "P", "Proof", "A.lean"),
              "/-! first_unjustified_step: TBD -/\ntheorem t : True := trivial\n")
        errors = pre_pr_check.check_lean_headers(root)[0]
        self.assertTrue(any("first_unjustified_step" in e for e in errors), errors)

        # Audit 27 R2-M3: header-only table with arbitrary header names and punctuated empty tokens fail.
        write(os.path.join(root, "domains", "newpack", "P", "Spec", "A.lean"),
              "/-! Abstraction & Placeholder Ledger\n| Name | Kind | Why | Probe |\n| --- | --- | --- | --- |\n-/\ndef a := 1\n")
        errors = pre_pr_check.check_lean_headers(root)[0]
        self.assertTrue(any("0 data rows" in e for e in errors), errors)
        for bad_fus in (".", "--", "TBD.", "N/A.", "(none)"):
            write(os.path.join(root, "domains", "newpack", "P", "Proof", "A.lean"),
                  "/-! first_unjustified_step: %s -/\ntheorem t : True := trivial\n" % bad_fus)
            errors = pre_pr_check.check_lean_headers(root)[0]
            self.assertTrue(any("first_unjustified_step" in e for e in errors), (bad_fus, errors))

        # Audit 27 m1: punctuation-only N/A reason fails.
        self.assertFalse(pre_pr_check.control_result_ok("N/A()"))
        self.assertFalse(pre_pr_check.control_result_ok("N/A: ---"))
        # The waiver list names exactly the two pre-v2.2 frozen domains.
        self.assertEqual(sorted(pre_pr_check.LEGACY_FROZEN_LEAN_HEADER_WAIVERS),
                         ["domains/benchmark1d2d", "domains/swmm"])

    def test_live_repo_lean_headers_pass_with_only_the_named_waivers(self):
        errors, checked, waived = pre_pr_check.check_lean_headers(REPO)
        self.assertEqual(errors, [])
        self.assertEqual(set(waived) - set(pre_pr_check.LEGACY_FROZEN_LEAN_HEADER_WAIVERS), set())


class ScannerBlindSpotTests(unittest.TestCase):
    def scan(self, rel, text):
        root = tmpdir(self, "floodlean-leak-")
        write(os.path.join(root, *rel.split("/")), text)
        return [label for _, _, label in leak_scan.scan_repo(root)]

    def test_forward_slash_drives_file_uris_and_wsl_paths(self):
        self.assertIn("private-local-drive", self.scan("docs/a.md", "see %s/work/data\n" % DRIVE))
        self.assertIn("private-local-drive", self.scan("docs/a.md", "see /m" + "nt/c/Users/x\n"))
        self.assertIn("local-file-uri", self.scan("docs/a.md", "open file" + ":///home/x/report.pdf\n"))
        self.assertEqual(self.scan("docs/a.md", "see https://example.org/a and `file" + "://` URIs\n"), [])

    def test_gitlink_pointer_file_is_skipped_but_tracked_files_are_not(self):
        # `git worktree add` and submodules write a `.git` FILE holding the local checkout path.
        root = tmpdir(self, "floodlean-leak-")
        leaky = "gitdir: %s/work/repo/.git/worktrees/x\n" % DRIVE
        write(os.path.join(root, ".git"), leaky)
        write(os.path.join(root, "sub", ".git"), leaky)
        self.assertEqual(leak_scan.scan_repo(root), [])
        write(os.path.join(root, "docs", "a.md"), leaky)
        self.assertEqual([label for _, _, label in leak_scan.scan_repo(root)], ["private-local-drive"])
        # Only the exact name `.git` is skipped: tracked dotfiles that merely start with `.git` are still scanned.
        write(os.path.join(root, ".gitignore"), leaky)
        write(os.path.join(root, ".gitattributes"), leaky)
        self.assertEqual(sorted(rel for rel, _, _ in leak_scan.scan_repo(root)),
                         [".gitattributes", ".gitignore", "docs/a.md"])

    def test_orcid_checksum(self):
        good = "0009-0009-3288-8204"
        bad = "0009-0003-" + "2907-1906"
        self.assertTrue(leak_scan.orcid_checksum_ok(good))
        self.assertTrue(leak_scan.orcid_checksum_ok("0000-0002-1825-0097"))
        self.assertTrue(leak_scan.orcid_checksum_ok("0000-0000-0000-001X"))  # check character X (= 10)
        self.assertFalse(leak_scan.orcid_checksum_ok("0000-0000-0000-" + "0010"))
        self.assertFalse(leak_scan.orcid_checksum_ok(bad))
        self.assertEqual(self.scan("ATTRIBUTION.md", "ORCID %s\n" % good), [])
        self.assertIn("invalid-orcid-checksum", self.scan("paper/main.tex", "ORCID %s\n" % bad))

    def test_retired_terms_in_tex_and_lean_with_allowlist(self):
        word = "cert" + "ified"
        self.assertIn("retired-term-cert", self.scan("paper/main.tex", "A %s solver.\n" % word))
        self.assertIn("retired-term-cert", self.scan("domains/x/P/Spec/A.lean", "-- %s limiter\n" % word))
        self.assertEqual(self.scan("paper/main.tex", "In %s Programs and Proofs (CPP).\n" % word.title()), [])

    def test_claim_map_unicode_en_dash_ranges(self):
        root = tmpdir(self, "floodlean-claim-")
        summary_body = " ".join("word%d" % i for i in range(260))
        write(os.path.join(root, "manuscript.md"),
              "# Paper\n\n## Plain-Language Executive Summary\n\n%s\n\nline\n\n## What Lean Does NOT Prove\n\nscope\n"
              % summary_body)
        write(os.path.join(root, "CLAIM_MAP.md"), "| C1 | L2\u2013L3 |\n")
        self.assertEqual(check_claim_map.check_claim_map(os.path.join(root, "CLAIM_MAP.md"),
                                                         os.path.join(root, "manuscript.md")), [])
        write(os.path.join(root, "CLAIM_MAP.md"), "| C1 | L2\u2013L99 |\n")
        errs = check_claim_map.check_claim_map(os.path.join(root, "CLAIM_MAP.md"), os.path.join(root, "manuscript.md"))
        self.assertTrue(any("exceeds manuscript length" in e for e in errs), errs)

        # Audit 27 M2: prose-only mention, fenced (``` or ~~~) or HTML-commented heading fails.
        write(os.path.join(root, "manuscript.md"),
              "# Paper\n\nThis sentence mentions what Lean does not prove.\n\n```md\n## What Lean Does NOT Prove\n```\n"
              "~~~md\n## What Lean Does NOT Prove\n~~~\n<!--\n## What Lean Does NOT Prove\n-->\n")
        write(os.path.join(root, "CLAIM_MAP.md"), "| C1 | L1 |\n")
        errs = check_claim_map.check_claim_map(os.path.join(root, "CLAIM_MAP.md"), os.path.join(root, "manuscript.md"))
        self.assertTrue(any("What Lean Does NOT Prove" in e for e in errs), errs)
        self.assertTrue(any("Plain-Language Executive Summary" in e for e in errs), errs)

    def test_claim_map_scope_heading_is_proof_system_neutral(self):
        # docs/PROOF_SYSTEMS.md: the scope table may name any proof system; the legacy Lean heading stays valid.
        root = tmpdir(self, "floodlean-claim-neutral-")
        summary_body = " ".join("word%d" % i for i in range(260))
        write(os.path.join(root, "CLAIM_MAP.md"), "| C1 | L2\u2013L3 |\n")
        accepted = ("What the Proof Does NOT Prove", "What the Proofs Do NOT Prove",
                    "What Lean Does NOT Prove", "What Isabelle/HOL Does NOT Prove", "What Rocq 9.0 Does NOT Prove")
        for heading in accepted:
            write(os.path.join(root, "manuscript.md"),
                  "# Paper\n\n## Plain-Language Executive Summary\n\n%s\n\n## %s\n\nscope\n" % (summary_body, heading))
            errs = check_claim_map.check_claim_map(os.path.join(root, "CLAIM_MAP.md"), os.path.join(root, "manuscript.md"))
            self.assertEqual(errs, [], (heading, errs))
        for heading in ("What This Paper Shows", "Proof Scope", "What the proof proves"):
            write(os.path.join(root, "manuscript.md"),
                  "# Paper\n\n## Plain-Language Executive Summary\n\n%s\n\n## %s\n\nscope\n" % (summary_body, heading))
            errs = check_claim_map.check_claim_map(os.path.join(root, "CLAIM_MAP.md"), os.path.join(root, "manuscript.md"))
            self.assertTrue(any("What the Proof Does NOT Prove" in e for e in errs), (heading, errs))

    def test_drift_check_reads_readme_without_tasks_md(self):
        repo = TwoDomainRepo(self)
        repo.write("README.md", "| **thm-swmm-one** | proof | kernel-verified |\n")
        self.assertFalse(os.path.exists(repo.path("TASKS.md")))
        self.assertIn("README.md", lint_docs.drift_files(repo.root))
        reg = lib.load_registry(repo.root)
        issues = lib.Issues()
        lint_docs.check_drift(reg, issues, strict=True)
        self.assertTrue(any("status drift" in e for e in issues.errors), issues.errors)


# ==========================================================================
# Campaign Ledger (registry/campaign_ledger.json)
# ==========================================================================

class CampaignLedgerTests(unittest.TestCase):
    def test_live_ledger_validates(self):
        reg = lib.load_registry(REPO)
        self.assertEqual([e for e in reg.issues.errors if "campaign" in e], [])
        self.assertGreaterEqual(reg.campaigns, 5)
        with open(os.path.join(REPO, "registry", "campaign_ledger.json"), encoding="utf-8") as handle:
            ledger = json.load(handle)
        outcomes = {r["outcome"] for c in ledger["campaigns"] for r in c["records"]}
        self.assertTrue({"REFUTED", "FAIL"} <= outcomes, "negative results must be recorded")

    def test_ledger_mutations_fail(self):
        with open(os.path.join(REPO, "registry", "campaign_ledger.json"), encoding="utf-8") as handle:
            base = json.load(handle)
        mutations = (
            lambda d: d["campaigns"][0].update(visibility="internal"),
            lambda d: d["campaigns"][0]["denominators"].update(candidates=99),
            lambda d: d["campaigns"][0]["records"][0].update(outcome="KERNEL-VERIFIED"),
            lambda d: d["campaigns"][0].update(evidence=["does/not/exist.md"]),
            lambda d: d["campaigns"][3].update(private_aggregate={"count": 3, "label": "private"}),
            lambda d: d["campaigns"].append(copy.deepcopy(d["campaigns"][0])),
            lambda d: d.pop("scope"),
        )
        for idx, mutate in enumerate(mutations):
            data = copy.deepcopy(base)
            mutate(data)
            issues = lib.Issues()
            lib.validate_campaign_ledger(data, "ledger", issues, REPO)
            self.assertTrue(issues.errors, "mutation %d was accepted" % idx)


# ==========================================================================
# Property a: status non-escalation
# ==========================================================================

AGENTS = ("agent-a", "claude-builder", "gemini-ref", "owner")
TYPES = lib.EVENT_TYPES
ANY_STATUS = lib.STATUSES + ("kernel-verified",)
ANY_LEAN = lib.LEAN_STATUSES + ("cert" + "ified", "Model-Proved")


def random_event(rng, item_id, n):
    etype = rng.choice(TYPES)
    ts = dt.datetime(2026, 12, 10, 0, 0, 0) + dt.timedelta(minutes=n)
    event = {
        "schema": 1,
        "event_id": "%s-%s-%08x" % (ts.strftime("%Y%m%dT%H%M%SZ"), rng.choice(("agent-a", "ref")), n),
        "item": item_id, "type": etype, "agent": rng.choice(AGENTS), "task": "t",
        "ts": ts.strftime("%Y-%m-%dT%H:%M:%SZ"), "summary": "event %d" % n,
    }
    if etype == "request-status" or rng.random() < 0.15:
        if rng.random() < 0.8:
            event["requested_status"] = rng.choice(ANY_STATUS)
        if rng.random() < 0.8:
            event["requested_lean"] = rng.choice(ANY_LEAN)
        event["evidence"] = ["domains/swmm/FloodLeanSwmm/X.lean"]
    if etype == "claim":
        event["expires"] = (ts + dt.timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    if rng.random() < 0.1:
        event["expect_status"] = rng.choice(lib.STATUSES)
    if rng.random() < 0.05:
        event[rng.choice(("lean_status", "status", "kernel_verified", "verdict"))] = "kernel-verified"
    return event


class StatusNonEscalationProperty(unittest.TestCase):
    def test_no_event_history_reaches_a_gate_status_without_a_receipt(self):
        rng = random.Random(SEED)
        repo = TwoDomainRepo(self)
        base = lib.load_registry(repo.root)
        trees = lib.domain_tree_hashes(repo.root)
        item_id = "thm-swmm-one"
        histories = rejected = 0
        for _history in range(240):
            events = []
            for n in range(rng.randint(1, 12)):
                ev = random_event(rng, item_id, n)
                issues = lib.Issues()
                lib.validate_event(ev, "e", issues, expect_item=item_id, expect_id=ev["event_id"])
                if issues.errors:
                    rejected += 1  # exactly what load_registry would drop
                    continue
                events.append(ev)
            events.sort(key=lambda e: (e["ts"], e["event_id"]))
            reg = copy.copy(base)
            reg.events = {item_id: events}
            reg.certificates, reg.cert_facts = [], {}
            derived = lib.derive_item(reg, item_id, "2026-12-11T00:00:00Z", trees)
            self.assertNotIn(derived["lean_status"], GATE_STATUSES, events)
            self.assertIn(derived["lean_status"], ("none",) + lib.REQUESTABLE_LEAN)
            self.assertNotIn(derived["status"], ("accepted", "published", "in-review", "revising"))
            # owner-decision events are inert: removing them never changes the derived state
            reg.events = {item_id: [e for e in events if e["type"] != "owner-decision"]}
            again = lib.derive_item(reg, item_id, "2026-12-11T00:00:00Z", trees)
            self.assertEqual((derived["status"], derived["lean_status"]), (again["status"], again["lean_status"]))
            histories += 1
        self.assertGreaterEqual(histories, 200)
        self.assertGreater(rejected, 0, "the generator must include forged requests")

    def test_non_verifying_receipts_never_yield_kernel_verified(self):
        rng = random.Random(SEED + 1)
        repo = TwoDomainRepo(self)
        trees = lib.domain_tree_hashes(repo.root)
        base = lib.load_registry(repo.root)
        good = {"result": "pass", "sandbox": "bubblewrap", "dirty": False, "paranoid": True,
                "paranoid_source": "log", "formal_tree_sha256": trees["domains/swmm"],
                "theorems": ["FloodLeanSwmm.X.one"], "log_sha256": "c" * 64, "domain": "domains/swmm"}
        good_facts = {"domain": "domains/swmm", "clean_archive": True, "gate_version": 3}
        breakers = (
            lambda r, f: r.update(result="fail"), lambda r, f: r.update(sandbox="unsandboxed"),
            lambda r, f: r.update(dirty=True), lambda r, f: r.update(paranoid=False),
            lambda r, f: r.update(paranoid_source="declared"), lambda r, f: f.update(clean_archive=False),
            lambda r, f: r.update(formal_tree_sha256="d" * 64), lambda r, f: r.update(domain="domains/other"),
            lambda r, f: (r.pop("domain"), f.update(domain="domains/other")),
            lambda r, f: r.update(theorems=["FloodLeanSwmm.X.two"]),
            lambda r, f: (f.update(gate_version=1), f.update(pristine=False)),
        )
        for _ in range(220):
            record, facts = copy.deepcopy(good), copy.deepcopy(good_facts)
            for brk in rng.sample(breakers, rng.randint(1, 3)):
                brk(record, facts)
            reg = copy.copy(base)
            reg.events = {}
            reg.certificates, reg.cert_facts = [("c", record)], {"c": facts}
            derived = lib.derive_item(reg, "thm-swmm-one", "2026-12-11T00:00:00Z", trees)
            self.assertNotEqual(derived["lean_status"], "kernel-verified", (record, facts))
        reg = copy.copy(base)
        reg.certificates, reg.cert_facts = [("c", good)], {"c": good_facts}
        self.assertEqual(lib.derive_item(reg, "thm-swmm-one", "2026-12-11T00:00:00Z", trees)["lean_status"],
                         "kernel-verified")


# ==========================================================================
# Property b: per-domain hash isolation and DOMAIN= normalization
# ==========================================================================

class DomainIsolationProperty(unittest.TestCase):
    def test_editing_one_domain_never_changes_another(self):
        rng = random.Random(SEED + 2)
        repo = TwoDomainRepo(self)
        for _ in range(60):
            target, other = rng.sample(("swmm", "other"), 2)
            before_other = repo.tree(other)
            before_target = repo.tree(target)
            rel = "domains/%s/%s" % (target, rng.choice(("A.lean", "Sub/B.lean", "spec/headline.txt", "notes.md")))
            action = rng.choice(("write", "crlf", "delete", "ignored"))
            if action == "ignored":
                repo.write("domains/%s/.lake/build/x.olean" % target, str(rng.random()))
                self.assertEqual(repo.tree(target), before_target)
            elif action == "delete":
                if os.path.exists(repo.path(rel)):
                    os.remove(repo.path(rel))
            else:
                body = "theorem t%d : True := trivial\n" % rng.randint(0, 10 ** 6)
                write(repo.path(rel), body, newline="\r\n" if action == "crlf" else "\n")
                lf_hash = repo.tree(target)
                write(repo.path(rel), body, newline="\n" if action == "crlf" else "\r\n")
                self.assertEqual(repo.tree(target), lf_hash, "CRLF/LF must hash identically")
            repo.write("gate/gate.sh", "# %f\n" % rng.random())
            self.assertEqual(repo.tree(other), before_other)

    def test_domain_line_normalization_and_binding(self):
        rng = random.Random(SEED + 3)
        names = ("swmm", "benchmark1d2d", "faer_direct_accel", "other")
        prefixes = ("", "/tmp/floodlean-tier-a-%06d/src/", "/home/runner/work/x/", "C:\\w\\", "/w/a b/")
        garbage = ("swmm", "/tmp/x/swmm", "../domains/swmm", "domains/", "domains/Up", "domains/a/b",
                   "", "domains/../etc", "/tmp/domains/x y")
        for _ in range(300):
            if rng.random() < 0.7:
                name = rng.choice(names)
                prefix = rng.choice(prefixes)
                if "%" in prefix:
                    prefix = prefix % rng.randint(0, 999999)
                sep = "\\" if prefix.startswith("C:") else "/"
                raw = prefix + "domains" + sep + name + rng.choice(("", sep))
                expected = "domains/" + name
            else:
                raw, expected = rng.choice(garbage), None
            self.assertEqual(lib.normalize_domain(raw), expected, raw)
            facts = lib.parse_gate_log(gate_log(domain=raw))
            if expected is None:
                self.assertIsNone(facts["domain"], raw)
                self.assertIsNotNone(facts["domain_error"], raw)
            else:
                self.assertEqual(facts["domain"], expected, raw)
        dup = lib.parse_gate_log(gate_log(domain="domains/swmm", extra_domain_lines=("DOMAIN=domains/other",)))
        self.assertIsNone(dup["domain"])
        self.assertIn("2 DOMAIN= lines", dup["domain_error"])


# ==========================================================================
# Property c: schema-2 receipt and control-veto soundness
# ==========================================================================

SAME_FAMILY = (("fable", "claude-opus"), ("mythos", "anthropic"), ("Gemini 3 Neon", "gemma"),
               ("carbon", "google"), ("gpt-5", "codex"), ("claude-fable-5.2", "sonnet"))
LANES = ("R-A", "R-B", "R-C", "R-D", "R-E", "R-F", "R-0")


def _falsely_cleared(rng, r):
    where = rng.choice(LANES + ("top",))
    token = rng.choice(("FALSELY-CLEARED", "falsely-cleared", " Falsely-Cleared "))
    if where == "top":
        r["controls"][rng.choice(("C1", "C7", "C8"))] = token
    else:
        lane = r["lanes"].setdefault(where, {"verdict": "CLEAR"} if where != "R-0" else r["lanes"]["R-0"])
        lane.setdefault("controls", {"C8": "FLAGGED"})[rng.choice(("C2", "C8"))] = token


BAD_MUTATIONS = {
    "same-family": lambda rng, r: r.update(zip(("builder_family", "reviewer_family"), rng.choice(SAME_FAMILY))),
    "missing-R-0": lambda rng, r: r["lanes"].pop("R-0"),
    "null-R-0": lambda rng, r: r["lanes"].update({"R-0": None}),
    "R-0-disagrees": lambda rng, r: r["lanes"]["R-0"].update(agrees=False),
    "R-0-counterexample": lambda rng, r: r["lanes"]["R-0"].update(counterexample_found=True),
    "falsely-cleared": _falsely_cleared,
    "saturated-accept": lambda rng, r: r.update(saturation="SATURATED_HANDOVER",
                                                verdict=rng.choice(sorted(pre_pr_check.ACCEPTED_VERDICTS))),
    "bare-na": lambda rng, r: r["controls"].update(C5=rng.choice(("N/A", "n/a ", "N/ABSOLUTELY"))),
    "r-e-no-c8": lambda rng, r: r["lanes"]["R-E"]["controls"].pop("C8"),
    "lane-not-clear": lambda rng, r: r["lanes"]["R-A"].update(verdict="FLAGGED"),
    "open-major": lambda rng, r: r.update(open_majors=1),
    "stale-context": lambda rng, r: r.update(fresh_context=False),
    "revise": lambda rng, r: r.update(verdict="REVISE"),
    "no-fus": lambda rng, r: r.update(first_unjustified_step="  "),
}
DOWNGRADES = {
    "drop-schema": lambda rng, r: r.pop("schema"),
    "schema-1": lambda rng, r: r.update(schema=1),
}
BENIGN = (
    lambda rng, r: r.update(first_unjustified_step="step %d is unproved" % rng.randint(1, 99)),
    lambda rng, r: r["controls"].update(C4=rng.choice(("FLAGGED", "NOT-CLEARED", "N/A: no pumps", "n/a (dry)"))),
    lambda rng, r: r["lanes"].update({"R-C": {"verdict": "clear", "open_blockers": 0, "open_majors": 0}}),
    lambda rng, r: r.update(review_passes=rng.randint(1, 9)),
    lambda rng, r: r.update(verdict=rng.choice(sorted(pre_pr_check.ACCEPTED_VERDICTS))),
    lambda rng, r: r.update(builder_family=rng.choice(("openai-gpt-5", "gemini-3-neon", "llama-4"))),
    lambda rng, r: r.update(saturation="NOT_REACHED"),
)


class ReceiptSoundnessProperty(unittest.TestCase):
    def test_randomized_mutations(self):
        rng = random.Random(SEED + 4)
        check = ReceiptChecker(self)
        bad_names = sorted(BAD_MUTATIONS)
        seen = set()
        for _ in range(320):
            receipt = valid_receipt()
            for benign in rng.sample(BENIGN, rng.randint(0, 3)):
                benign(rng, receipt)
            if rng.random() < 0.25:
                self.assertTrue(check(receipt, min_schema=2)[0], receipt)
                continue
            if rng.random() < 0.2:
                name = rng.choice(sorted(DOWNGRADES))
                DOWNGRADES[name](rng, receipt)
                ok, errs = check(receipt, min_schema=2)
            else:
                names = rng.sample(bad_names, rng.randint(1, 3))
                applied = []
                for name in names:
                    try:
                        BAD_MUTATIONS[name](rng, receipt)
                    except (AttributeError, KeyError, TypeError):
                        continue  # an earlier mutation removed what this one edits
                    applied.append(name)
                if not applied:
                    continue
                name = ",".join(applied)
                ok, errs = check(receipt, min_schema=rng.choice((1, 2)))
            seen.add(name)
            self.assertFalse(ok, "mutation %s was accepted: %s" % (name, json.dumps(receipt)))
        self.assertTrue(all(any(n in s for s in seen) for n in BAD_MUTATIONS), seen)

    def test_cli_flags_reach_the_validator(self):
        root = tmpdir(self, "floodlean-cli-")
        receipt = valid_receipt()
        del receipt["schema"]
        path = os.path.join(root, "receipt.json")
        write(path, json.dumps(receipt))
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            rc = pre_pr_check.main(["--root", root, "--skip-dco", "--review-receipt", path,
                                    "--min-receipt-schema", "2"])
        self.assertEqual(rc, 1)
        self.assertIn("silent downgrade", err.getvalue())


if __name__ == "__main__":
    unittest.main()
