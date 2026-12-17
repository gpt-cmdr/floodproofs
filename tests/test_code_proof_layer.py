"""Tests for the opt-in L1.5 Code-Proof Middle Layer (code_proof/, gate/code_proof_gate.sh).

Pure-stdlib checks run everywhere; the strict-C99 build-and-run check runs only where bash and gcc
are on PATH on a POSIX host (it is skipped, never faked, elsewhere).

Run with:
  python -I -B -m unittest discover -s tests -v
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import sys
import unittest

sys.dont_write_bytecode = True
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = os.path.join(REPO, "code_proof", "trust_core", "BINDINGS.sha256")
PINS = os.path.join(REPO, "code_proof", "PINS.toml")
GATE = os.path.join(REPO, "gate", "code_proof_gate.sh")
DOC = os.path.join(REPO, "docs", "L15_CODE_PROOF_LAYER.md")
ROLES = {"c_source", "c_header", "c_test", "contract", "l1_spec", "l1_challenge",
         "proofcert_statement", "proofcert_proof", "receipt"}


def lf_sha256(path):
    """LF-normalised SHA-256, identical to gate/gate.sh and gate/code_proof_gate.sh lfsum."""
    with open(path, "rb") as handle:
        return hashlib.sha256(handle.read().replace(b"\r\n", b"\n")).hexdigest()


def manifest_rows():
    rows = []
    with open(MANIFEST, "r", encoding="utf-8") as handle:
        for lineno, line in enumerate(handle, 1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            rows.append((lineno,) + tuple(line.split()))
    return rows


def read_text(path):
    with open(path, "r", encoding="utf-8") as handle:
        return handle.read()


class BindingManifestTests(unittest.TestCase):
    def test_rows_are_well_formed(self):
        rows = manifest_rows()
        self.assertTrue(rows, "binding manifest has no rows")
        for row in rows:
            self.assertEqual(len(row), 4, "line %d: expected <hash> <role> <path>" % row[0])
            _, digest, role, rel = row
            self.assertIn(role, ROLES, "line %d: unknown role %r" % (row[0], role))
            self.assertTrue(digest == "PENDING" or re.fullmatch(r"[0-9a-f]{64}", digest),
                            "line %d: malformed hash" % row[0])
            self.assertFalse(rel.startswith("/") or ".." in rel or "\\" in rel,
                             "line %d: path must be repo-relative POSIX" % row[0])

    def test_bound_rows_match_files(self):
        bound = [r for r in manifest_rows() if r[1] != "PENDING"]
        self.assertGreaterEqual(len(bound), 6, "every C file and the contract must be bound")
        for lineno, digest, _role, rel in bound:
            path = os.path.join(REPO, *rel.split("/"))
            self.assertTrue(os.path.isfile(path), "line %d: %s missing" % (lineno, rel))
            self.assertEqual(lf_sha256(path), digest, "line %d: %s drifted" % (lineno, rel))

    def test_frozen_targets_are_bound_and_match_their_files(self):
        targets = {rel for _, digest, role, rel in manifest_rows()
                   if role == "l1_spec" and digest != "PENDING"}
        for domain in ("fenchel_zero_solve_cert", "rtz_quantized_sdd_kron"):
            rel = f"domains/{domain}/spec/SHA256SUMS.txt"
            self.assertIn(rel, targets)
            for row in read_text(os.path.join(REPO, rel)).splitlines():
                digest, path = row.split(maxsplit=1)
                source = os.path.join(REPO, "domains", domain, path.lstrip("*"))
                self.assertEqual(lf_sha256(source), digest, source)

    def test_every_trust_core_source_is_bound(self):
        bound_paths = {r[3] for r in manifest_rows() if r[1] != "PENDING"}
        core = os.path.join(REPO, "code_proof", "trust_core")
        for name in sorted(os.listdir(core)):
            if name.endswith((".c", ".h")):
                self.assertIn("code_proof/trust_core/" + name, bound_paths,
                              "%s is not bound in BINDINGS.sha256" % name)


class ToolchainIsolationTests(unittest.TestCase):
    def test_sidecar_toolchain_is_pinned_and_distinct_from_l1_gate(self):
        pins = read_text(PINS)
        sidecar = re.search(r'^\s*lean_toolchain\s*=\s*"([^"]+)"', pins, re.M)
        self.assertIsNotNone(sidecar)
        gate = re.search(r'^TOOLCHAIN="([^"]+)"$', read_text(os.path.join(REPO, "gate", "gate.sh")), re.M)
        self.assertIsNotNone(gate)
        self.assertEqual(sidecar.group(1), "leanprover/lean4:v4.35.0")
        self.assertNotEqual(sidecar.group(1), gate.group(1))

    def test_no_l1_domain_uses_the_sidecar_toolchain(self):
        sidecar = "leanprover/lean4:v4.35.0"
        domains = os.path.join(REPO, "domains")
        for name in sorted(os.listdir(domains)):
            pin = os.path.join(domains, name, "lean-toolchain")
            if os.path.isfile(pin):
                self.assertNotEqual(read_text(pin).strip(), sidecar,
                                    "domains/%s must stay on the L1 gate toolchain" % name)

    def test_excluded_noncommercial_dependency_is_not_pinned_as_a_dependency(self):
        pins = read_text(PINS)
        before_excluded = pins.split("[excluded]", 1)[0]
        self.assertNotIn("lean-compcert", before_excluded)


class ScopeDisclosureTests(unittest.TestCase):
    def test_doc_carries_not_proved_table(self):
        doc = read_text(DOC)
        self.assertIn("## What L1.5 Code Proof Does NOT Prove", doc)
        for topic in ("CUDA concurrency", "Termination", "Stack overflow", "Miscompilation",
                      "Hardware faults", "wraps"):
            self.assertIn(topic, doc, "NOT-proved table is missing %r" % topic)


@unittest.skipUnless(os.name == "posix" and shutil.which("bash") and shutil.which("gcc"),
                     "needs bash and gcc on a POSIX host")
class GateExecutionTests(unittest.TestCase):
    def run_gate(self, *args):
        return subprocess.run(["bash", GATE] + list(args), cwd=REPO, capture_output=True,
                              text=True, timeout=600)

    def test_strict_c99_build_and_smoke_tests_pass(self):
        proc = self.run_gate("--bindings", "--allow-pending", "--compile")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("SUMMARY: PASS", proc.stdout)
        self.assertIn("CODE-PROOF GATE PASS", proc.stdout)
        self.assertIn("[pending]", proc.stdout, "pending rows must be listed, never hidden")

    def test_pending_bindings_fail_without_explicit_opt_in(self):
        proc = self.run_gate("--bindings")
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
        self.assertIn("PENDING", proc.stderr)


if __name__ == "__main__":
    unittest.main()
