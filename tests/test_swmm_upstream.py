"""Tests for scripts/swmm_upstream.py. Standard library only, no network:

    python -m unittest tests.test_swmm_upstream -v
"""

import copy
import json
import os
import sys
import unittest

sys.dont_write_bytecode = True
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "scripts"))

import swmm_upstream as s  # noqa: E402

A = "a" * 40
B = "b" * 40
C = "c" * 40

SLOT_OUTPUT = """
=== eng:legacy :: slot_surcharge_varstep_divergence.inp
ROUTING_STEP VARIABLE_STEP trials | continuity%    dt min / avg / max   iters  %nonconv
           5             0      8 |      -0.317    5.00   5.00   5.00    2.01     0.00
          20             0      8 |      -0.318   20.00  20.00  20.00    4.34     0.00
          23             0      8 |       1.696    3.00  22.98  23.00    8.00    99.79
          30             0      8 |     -12.915   30.00  30.00  30.00    7.90    91.67
          23             0    200 |      -0.317    3.00  22.98  23.00   13.09     0.32
          30          0.75      8 |     -22.657    0.50  26.41  30.00    7.66    83.74

=== eng:legacy :: side_orifice_nonmonotone.inp
  time(s)   head above crest (ft)   orifice flow (cfs)
      160                  1.0004               0.7131   <-- head up, flow down
  NON-MONOTONE: head 0.9978 -> 1.0004 ft, flow 0.8468 -> 0.7131 cfs (-15.8 %)

=== fixed:legacy :: slot_surcharge_varstep_divergence.inp
ROUTING_STEP VARIABLE_STEP trials | continuity%    dt min / avg / max   iters  %nonconv
          30             0      8 |      -0.300   30.00  30.00  30.00    3.00     0.00
          30             0    200 |      -0.301   30.00  30.00  30.00    3.00     0.00
          30          0.75      8 |      -0.298    9.00  16.18  30.00    3.00     0.15

=== fixed:legacy :: side_orifice_nonmonotone.inp
  time(s)   head above crest (ft)   orifice flow (cfs)
      160                  1.0004               0.8700
"""


class PinsFile(unittest.TestCase):
    def test_committed_pins_are_valid(self):
        pins = s.load_pins()
        self.assertIn("dickinson", pins["repos"])
        self.assertIn("Dickinson", pins["repos"]["dickinson"]["credit"])

    def test_rejects_unknown_ref_in_verified(self):
        pins = copy.deepcopy(s.load_pins())
        pins["findings"][0]["verified"]["no-such-ref"] = A
        with self.assertRaises(ValueError):
            s.validate_pins(pins)

    def test_rejects_short_sha(self):
        pins = copy.deepcopy(s.load_pins())
        pins["refs"][0]["sha"] = "07c371f8"
        with self.assertRaises(ValueError):
            s.validate_pins(pins)

    def test_xsect_lean_theorems_named(self):
        for f in s.load_pins()["findings"]:
            if f["check"] == "xsect-lean":
                self.assertTrue(f.get("theorems"), f["id"])


class Heads(unittest.TestCase):
    def test_version_ordering(self):
        tags = ["v6.0.0-alpha.3", "v6.0.0-alpha.10", "v6.0.0-beta.1", "v6.0.0", "v5.2.4"]
        self.assertEqual(max(tags, key=s.version_key), "v6.0.0")
        self.assertLess(s.version_key("v6.0.0-alpha.3"), s.version_key("v6.0.0-alpha.10"))
        self.assertLess(s.version_key("v5.2.4"), s.version_key("v5.2.10"))

    def test_tag_pattern_picks_newest_and_ignores_others(self):
        remote = {"refs/tags/v6.0.0-alpha.3": A, "refs/tags/v6.0.0-alpha.4": B,
                  "refs/tags/py-v6.0.0a4.dev3": C, "refs/heads/develop": C}
        entry = {"tag_pattern": r"^v6\.\d+\.\d+(-[A-Za-z]+\.\d+)?$"}
        self.assertEqual(s.resolve_head(entry, remote), ("refs/tags/v6.0.0-alpha.4", B))

    def test_branch_ref(self):
        self.assertEqual(s.resolve_head({"ref": "refs/heads/develop"},
                                        {"refs/heads/develop": A}), ("refs/heads/develop", A))
        self.assertIsNone(s.resolve_head({"ref": "refs/heads/gone"}, {}))

    def test_path_matching(self):
        watched = ["src/legacy/engine/dynwave.c", "src/engine/hydraulics/"]
        self.assertTrue(s.path_matches("src/engine/hydraulics/DynamicWave.cpp", watched))
        self.assertTrue(s.path_matches("src/legacy/engine/dynwave.c", watched))
        self.assertFalse(s.path_matches("src/legacy/engine/runoff.c", watched))
        self.assertFalse(s.path_matches("docs/src/engine/hydraulics/x.md", watched))


class Status(unittest.TestCase):
    finding = {"id": "F", "paths": {"epa": ["src/solver/dynwave.c"]}, "verified": {"r": A}}
    ref = {"id": "r", "repo": "epa"}

    def test_current(self):
        self.assertEqual(s.derive_status(self.finding, self.ref, A, {})[0], s.CURRENT)

    def test_stale_when_watched_file_changed(self):
        status, files = s.derive_status(self.finding, self.ref, B,
                                        {A: ["README.md", "src/solver/dynwave.c"]})
        self.assertEqual((status, files), (s.STALE, ["src/solver/dynwave.c"]))

    def test_carried_when_only_other_files_changed(self):
        self.assertEqual(s.derive_status(self.finding, self.ref, B, {A: ["README.md"]})[0],
                         s.CARRIED)

    def test_stale_when_diff_unavailable(self):
        self.assertEqual(s.derive_status(self.finding, self.ref, B, {A: None})[0], s.STALE)

    def test_unverified(self):
        self.assertEqual(s.derive_status(self.finding, {"id": "x", "repo": "epa"}, A, {})[0],
                         s.UNVERIFIED)


class Reproducers(unittest.TestCase):
    def setUp(self):
        self.parsed = s.parse_reproducer_output(SLOT_OUTPUT)

    def test_parse(self):
        self.assertEqual(len(self.parsed["eng:legacy"]["slot"]), 6)
        self.assertTrue(self.parsed["eng:legacy"]["orifice_nonmonotone"])
        self.assertFalse(self.parsed["fixed:legacy"]["orifice_nonmonotone"])

    def test_lean_error_formats(self):
        lake = "error: SwmmXsect/Data.lean:38:59: Tactic `decide` failed"
        lean = "SwmmXsect/Data.lean:40:7: error: unknown identifier"
        got = [(m["f1"] or m["f2"], m["l1"] or m["l2"]) for m in s.LEAN_ERR.finditer(lake + "\n" + lean)]
        self.assertEqual(got, [("SwmmXsect/Data.lean", "38"), ("SwmmXsect/Data.lean", "40")])

    def test_classify_defect_present(self):
        c = s.classify_slot(self.parsed["eng:legacy"]["slot"])
        self.assertTrue(c["OS-F1"]["present"])
        self.assertIn("23", c["OS-F1"]["detail"])
        self.assertTrue(c["OS-F2"]["present"])
        self.assertTrue(c["OS-F3"]["present"])

    def test_classify_defect_absent(self):
        c = s.classify_slot(self.parsed["fixed:legacy"]["slot"])
        self.assertFalse(c["OS-F1"]["present"])
        self.assertFalse(c["OS-F2"]["present"])
        self.assertFalse(c["OS-F3"]["present"])


class Record(unittest.TestCase):
    def test_record_moves_pin_and_marks_verified(self):
        pins = copy.deepcopy(s.load_pins())
        results = {"checks": {"hc-swmm6_rel": {
            "sha": C, "ref": "refs/heads/swmm6_rel",
            "by_binary": {"legacy": {"OS-F1": {"present": True, "detail": ""},
                                     "OS-F5": {"present": None, "detail": "not run"}}},
            "source": {"xsect-lean": {"ok": True}, "DX-1": {"present": False, "detail": ""}}}}}
        changes = s.record(pins, results)
        ref = next(r for r in pins["refs"] if r["id"] == "hc-swmm6_rel")
        self.assertEqual(ref["sha"], C)
        by_id = {f["id"]: f for f in pins["findings"]}
        self.assertEqual(by_id["OS-F1"]["verified"]["hc-swmm6_rel"], C)
        self.assertEqual(by_id["DX-1"]["verified"]["hc-swmm6_rel"], C)
        self.assertNotEqual(by_id["OS-F5"]["verified"]["hc-swmm6_rel"], C)  # check did not run
        self.assertTrue(any("hc-swmm6_rel" in c for c in changes))
        s.validate_pins(pins)
        json.dumps(pins)


PROBE_EPA = """aFull 0.5105000000 sFull 0.1705495570 sMax 0.1816352782
A/Afull 0.0040755735  S/Sfull 6.011470971500e-04
A/Afull 0.0040755736  S/Sfull 1.915519392409e-12
A/Afull 0.0050000000  S/Sfull 4.281250000000e-05
rect_triang ok=1 aFull 0.500000  getAofY(yFull) 0.666667  wMax 2.000 getWofY(yFull) 1.333333
"""
PROBE_FIXED = """A/Afull 0.0040755735  S/Sfull 9.801506857267e-04
A/Afull 0.0040755736  S/Sfull 9.801507014310e-04
A/Afull 0.0050000000  S/Sfull 1.226562500000e-03
rect_triang ok=0 aFull 0.500000  getAofY(yFull) 0.666667  wMax 2.000 getWofY(yFull) 1.333333
"""


class Probe(unittest.TestCase):
    def test_probe_defects(self):
        r = s.parse_probe(PROBE_EPA)
        self.assertTrue(r["DX-1"]["present"])
        self.assertTrue(r["DX-2"]["present"])

    def test_probe_fixed(self):
        r = s.parse_probe(PROBE_FIXED)
        self.assertFalse(r["DX-1"]["present"])
        self.assertFalse(r["DX-2"]["present"])


class SourceRegex(unittest.TestCase):
    def test_strip_comments_keeps_lines_and_strings(self):
        src = 'a; // x\n/* y\n z */ b = "//not";\n'
        out = s.strip_c_comments(src)
        self.assertEqual(out.count("\n"), src.count("\n"))
        self.assertIn('"//not"', out)
        self.assertNotIn("x", out.replace("not", ""))

    def test_any_file_with_line_numbers(self):
        import pathlib
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "a.c").write_text("x\n*fasnh = (ycMax - y2) / (ycMax - ycMin);\n")
            (root / "b.cpp").write_text("nothing\n")
            spec = {"files": ["a.c", "b.cpp", "missing.c"],
                    "pattern": r"\(\s*ycMax\s*-\s*y2\s*\)\s*/\s*\(\s*ycMax\s*-\s*ycMin\s*\)"}
            (root / "c.c").write_text("/* old: (ycMax - y2) / (ycMax - ycMin)\n */ y = 1; // (ycMax - y2) / (ycMax - ycMin)\n")
            self.assertFalse(s.source_regex(root, {**spec, "files": ["c.c"]})["present"])
            r = s.source_regex(root, spec)
            self.assertTrue(r["present"])
            self.assertIn("a.c:2", r["detail"])
            self.assertIsNone(s.source_regex(root, {"files": ["missing.c"], "pattern": "x"})["present"])


LEDGER_RPT = """
  Flow Routing Continuity        hectare-m      10^6 ltr
  **************************     ---------     ---------
  External Inflow ..........         0.021         0.210
  External Outflow .........         0.021         0.210
  Flooding Loss ............         0.000         0.000
  Initial Stored Volume ....         0.236         2.356
  Final Stored Volume ......         0.254         2.539
  Continuity Error (%) .....        -7.123
"""


class InitStore(unittest.TestCase):
    def test_ledger_and_verdict(self):
        v = s.routing_ledger(LEDGER_RPT)
        self.assertEqual(v["init"], 2.356)
        self.assertEqual(v["final"], 2.539)
        r = s.initstore_verdict(v)
        self.assertTrue(r["present"])
        self.assertAlmostEqual(r["gain"], 0.183, places=6)

    def test_no_gain_is_absent(self):
        v = {"ext_in": 0.21, "ext_out": 0.21, "init": 2.539, "final": 2.539}
        self.assertFalse(s.initstore_verdict(v)["present"])

    def test_unbalanced_inflow_is_not_counted(self):
        v = {"ext_in": 0.5, "ext_out": 0.21, "init": 2.356, "final": 2.646}
        self.assertFalse(s.initstore_verdict(v)["present"])


if __name__ == "__main__":
    unittest.main()
