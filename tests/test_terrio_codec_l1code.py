"""Tests for the scripts of domains/terrio_codec_l1code. Standard library only, no network, no
Rust, Lean, Charon or Aeneas:

    python -I -B -m unittest discover -s tests -p test_terrio_codec_l1code.py -v

Everything that could write or delete works on temporary copies.
"""

import contextlib
import hashlib
import importlib.util
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PACK = os.path.join(REPO, "domains", "terrio_codec_l1code")


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def tree(root):
    """Every directory and every file (with its digest) below `root`."""
    found = {}
    for base, dirs, files in os.walk(root):
        for name in dirs:
            found[os.path.relpath(os.path.join(base, name), root)] = "directory"
        for name in files:
            path = os.path.join(base, name)
            with open(path, "rb") as fh:
                found[os.path.relpath(path, root)] = hashlib.sha256(fh.read()).hexdigest()
    return found


def write(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as fh:
        fh.write(data)


def link_directory(target, link):
    """A symlink, or on a Windows account without that right a junction."""
    try:
        os.symlink(target, link, target_is_directory=True)
    except OSError:
        import _winapi
        _winapi.CreateJunction(target, link)


class RegenExtractWorkDirectory(unittest.TestCase):
    """scripts/regen_extract.py may write to and delete only the directory that it creates."""

    LLBC = b"stub, not a real .llbc file\n"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="regen-test-")
        self.addCleanup(tmp.cleanup)
        self.tmp = os.path.realpath(tmp.name)
        self.pack, self.parent = os.path.join(self.tmp, "pack"), os.path.join(self.tmp, "parent")
        for name in ("scripts/regen_extract.py", "spec/extract.lock"):
            with open(os.path.join(PACK, *name.split("/")), "rb") as fh:
                write(os.path.join(self.pack, *name.split("/")), fh.read())
        shutil.copytree(os.path.join(PACK, "rust_src"), os.path.join(self.pack, "rust_src"),
                        ignore=shutil.ignore_patterns("target"))
        lock_path = os.path.join(self.pack, "spec", "extract.lock")
        with open(lock_path, "rb") as fh:
            self.lock = json.loads(fh.read().decode("utf-8"))
        for spec in self.lock["outputs"]["lean"].values():
            with open(os.path.join(PACK, *spec["committed"].split("/")), "rb") as fh:
                write(os.path.join(self.pack, *spec["committed"].split("/")), fh.read())
        self.lock["outputs"]["llbc"]["sha256"] = hashlib.sha256(self.LLBC).hexdigest()
        write(lock_path, json.dumps(self.lock).encode("utf-8"))
        # A scratch directory that already holds other people's files, also under the name `rust_src`.
        write(os.path.join(self.parent, "rust_src", "keep.txt"), b"unrelated\n")
        write(os.path.join(self.parent, "l1code-regen-earlier", "keep.txt"), b"unrelated\n")
        self.regen = load(os.path.join(self.pack, "scripts", "regen_extract.py"), "regen_under_test")
        self.created, self.removed, self.extracted_in, self.sabotage = [], [], [], None
        self.addCleanup(os.chdir, os.getcwd())

    def fake_run(self, cmd, cwd, env, *rest):
        """The pinned tools' version lines and outputs, without running them."""
        toolchain = self.lock["toolchain"]
        if cmd == ["charon", "version"]:
            return 0, toolchain["charon_version_line"] + "\n"
        if cmd == ["aeneas", "-version"]:
            return 0, toolchain["aeneas_version_line"] + "\n"
        self.extracted_in.append(os.path.dirname(os.path.realpath(cwd)))
        if cmd == self.lock["commands"]["charon"]:
            write(os.path.join(cwd, "terrio_codec.llbc"), self.LLBC)
            return 0, ""
        self.assertEqual(cmd, self.lock["commands"]["aeneas"])
        for name, spec in self.lock["outputs"]["lean"].items():
            with open(os.path.join(self.pack, *spec["committed"].split("/")), "rb") as fh:
                write(os.path.join(cwd, *name.split("/")), fh.read())
        return self.sabotage(cwd) if self.sabotage else (0, "")

    def main(self, *argv):
        real_mkdtemp, real_rmtree = tempfile.mkdtemp, shutil.rmtree

        def mkdtemp(*args, **kwargs):
            self.created.append(os.path.realpath(real_mkdtemp(*args, **kwargs)))
            return self.created[-1]

        def rmtree(path, *args, **kwargs):
            if os.path.realpath(path) not in self.created:  # stops before anything is lost
                raise AssertionError("tried to delete %s, which this run did not create" % path)
            self.removed.append(os.path.realpath(path))
            real_rmtree(path, *args, **kwargs)

        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(self.regen, "run", self.fake_run), \
                mock.patch.object(self.regen.tempfile, "mkdtemp", mkdtemp), \
                mock.patch.object(self.regen.shutil, "rmtree", rmtree), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = self.regen.main(["--aeneas-bin", self.tmp, *argv])
        return code, out.getvalue(), err.getvalue()

    def test_refuses_the_package_and_everything_in_it(self):
        link = os.path.join(self.tmp, "link")
        link_directory(self.pack, link)
        before = tree(self.pack)
        os.chdir(self.pack)
        for work in (".", self.pack, os.path.join(self.pack, "rust_src"), os.path.join(self.pack, "rust_src", "src"),
                     os.path.join(self.pack, "spec"), os.path.join("rust_src", ".."), link,
                     os.path.join(link, "rust_src")):
            with self.subTest(work=os.path.relpath(work, self.tmp)):
                code, _, err = self.main("--work", work)
                self.assertEqual(code, 1)
                self.assertIn("inside the source", err)
                self.assertEqual(tree(self.pack), before)
        self.assertEqual((self.created, self.removed, self.extracted_in), ([], [], []))

    def test_refuses_a_work_argument_that_is_no_directory(self):
        for work in ("", os.path.join(self.tmp, "missing"), os.path.join(self.parent, "rust_src", "keep.txt")):
            with self.subTest(work=work):
                code, _, err = self.main("--work", work)
                self.assertEqual(code, 1)
                self.assertIn("not an existing directory", err)
        self.assertEqual((self.created, self.removed), ([], []))

    def test_works_in_a_new_directory_and_leaves_the_rest_alone(self):
        before, source = tree(self.parent), tree(self.pack)
        code, out, err = self.main("--work", self.parent)
        self.assertEqual((code, err), (0, ""), out + err)
        self.assertIn("regen-extract: PASS", out)
        self.assertEqual(len(self.created), 1)
        self.assertEqual(os.path.dirname(self.created[0]), self.parent)
        self.assertEqual(set(self.extracted_in), set(self.created))
        self.assertEqual(self.removed, self.created)
        self.assertEqual((tree(self.parent), tree(self.pack)), (before, source))

    def test_a_package_below_the_work_directory_is_no_overlap(self):
        before = tree(self.tmp)
        code, out, err = self.main("--work", self.tmp)
        self.assertEqual(code, 0, out + err)
        self.assertEqual(tree(self.tmp), before)

    def test_failing_runs_remove_only_their_own_directory(self):
        def change_a_file(cwd):
            write(os.path.join(cwd, "lean", "FloodProofsTerrioCodec", "Extracted", "Funs.lean"), b"changed\n")
            return 0, ""

        def interrupt(cwd):
            raise KeyboardInterrupt

        before, source = tree(self.parent), tree(self.pack)
        for sabotage, message in ((change_a_file, "differs from committed"), (lambda cwd: (2, ""), "aeneas exited 2"),
                                  (lambda cwd: (0, "[Error] stub\n"), "fail-closed pattern"), (interrupt, None)):
            with self.subTest(message=message):
                self.sabotage = sabotage
                if message is None:
                    with self.assertRaises(KeyboardInterrupt):
                        self.main("--work", self.parent)
                else:
                    code, _, err = self.main("--work", self.parent)
                    self.assertEqual(code, 1)
                    self.assertIn(message, err)
                self.assertEqual((tree(self.parent), tree(self.pack)), (before, source))
        self.assertEqual(self.removed, self.created)
        self.assertEqual(len(self.created), 4)

    def test_keep_adds_one_directory_and_names_it(self):
        before = tree(self.parent)
        code, out, _ = self.main("--work", self.parent, "--keep")
        self.assertEqual((code, self.removed, len(self.created)), (0, [], 1))
        self.assertIn("kept: " + self.created[0], out)
        after = tree(self.parent)
        self.assertEqual({k: after[k] for k in before}, before)
        new = os.path.basename(self.created[0])
        self.assertEqual({k.split(os.sep)[0] for k in set(after) - set(before)}, {new})

    def test_removes_only_the_directory_whose_identity_it_recorded(self):
        work, identity = self.regen.create_work_dir(self.parent)
        with contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertFalse(self.regen.remove_work_dir(os.path.join(self.parent, "rust_src"), identity))
        self.assertIn("NOT removed", err.getvalue())
        self.assertTrue(os.path.exists(os.path.join(self.parent, "rust_src", "keep.txt")))
        self.assertTrue(self.regen.remove_work_dir(work, identity))
        self.assertFalse(os.path.exists(work))


class Hygiene(unittest.TestCase):
    """scripts/check_l1code_hygiene.py, on a copy of the package without its Rust and its build."""

    AXIOMS = "depends on axioms: [propext, Classical.choice, Quot.sound]"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="hygiene-test-")
        self.addCleanup(tmp.cleanup)
        self.tmp, self.pack = os.path.realpath(tmp.name), os.path.join(os.path.realpath(tmp.name), "pack")
        shutil.copytree(PACK, self.pack, ignore=shutil.ignore_patterns(".lake", "target", "build"))
        self.hygiene = load(os.path.join(self.pack, "scripts", "check_l1code_hygiene.py"), "hygiene_under_test")

    def errors(self, check, *args):
        found = []
        check(found, *args)
        return "\n".join(found)

    def test_every_entry_of_the_axiom_log_counts(self):
        names = self.hygiene.comparator_names()
        clean = "".join("'%s' %s\n" % (name, self.AXIOMS) for name in names)
        first, rest = clean.split("\n", 1)
        none, bad = "'%s' does not depend on any axioms" % names[0], first.replace("Quot.sound", "sorryAx")
        for log in (clean, clean.replace("\n", "\r\n"), clean.replace(", ", ",\n "), none + "\n" + rest):
            self.assertEqual(self.errors(self.hygiene.check_axiom_log, log), "")
        for log, message in (
                (bad + "\n" + rest, "sorryAx"),
                (bad + "\n" + clean, "sorryAx"),  # the clean entry follows
                (clean + bad + "\n", "sorryAx"),
                (bad + "\n" + none + "\n" + rest, "sorryAx"),
                (first + "\n" + clean, "2 entries for " + names[0]),
                (rest, "0 entries for " + names[0]),
                ("", "0 entries for " + names[-1]),
                (clean.replace("propext", "My.axiom", 1), "My.axiom"),
                (clean + first.replace(names[0], "Other.theorem") + "\n", "Other.theorem"),
                (clean + "PrintAxioms.lean:1:0: error: unknown constant\n", "something else"),
                (clean + "declaration uses 'sorry'\n", "something else")):
            with self.subTest(message=message, log=log[:60]):
                self.assertIn(message, self.errors(self.hygiene.check_axiom_log, log))

    def test_no_lean_file_may_go_around_the_kernel(self):
        self.assertEqual(self.errors(self.hygiene.check_banned), "")
        lib = "FloodProofsTerrioCodec"
        for name, line, message in (
                (lib + "/Proof/Tree.lean", "set_option debug.skipKernelTC true", "skipKernelTC"),
                (lib + "/Witness/Huffman.lean", '@[extern "c_name"] def f : Nat := 1', "extern"),
                (lib + "/Spec/Huffman.lean", "example : True := by native_decide", "native_decide"),
                (lib + "/Extracted/FunsExternal.lean", "axiom cheat : False", "axiom"),
                (lib + ".lean", "@[implemented_by f] def g : Nat := 1", "implemented_by"),
                ("Solution.lean", "theorem cheat : False := by sorry", "sorry"),
                ("spec/PrintAxioms.lean", "unsafe def h : Nat := 1", "unsafe"),
                ("Challenge.lean", "set_option debug.skipKernelTC true", "skipKernelTC"),
                ("Challenge/Huffman.lean", "private axiom cheat : False", "axiom"),
                ("Challenge/Huffman.lean", "theorem open_statement : True := by sorry", None),
                (lib + "/Proof/Tree.lean", "-- neither sorry nor an axiom", None),
                ("spec/generated/FunsExternal_Template.lean", "axiom another : Nat", None)):
            with self.subTest(name=name, line=line):
                path, old = os.path.join(self.pack, *name.split("/")), b""
                if os.path.exists(path):  # there is no root module so far
                    with open(path, "rb") as fh:
                        old = fh.read()
                write(path, old + b"\n" + line.encode("utf-8") + b"\n")
                found = self.errors(self.hygiene.check_banned)
                write(path, old)
                self.assertEqual(found, "") if message is None else self.assertIn("`%s` in %s" % (message, name), found)

    def test_the_records_belong_to_the_locked_files(self):
        self.assertEqual(self.errors(self.hygiene.check_extract_lock) + self.errors(self.hygiene.check_evidence), "")
        path = os.path.join(self.pack, "spec", "extract.lock")
        with open(path, "rb") as fh:
            old = fh.read()
        lock = json.loads(old.decode("utf-8"))
        for digest, message in ((lock["source"]["files"]["rust_src/src/huffman.rs"], "extraction_2.txt"),
                                (lock["outputs"]["llbc"]["sha256"], "external_calls.txt")):
            write(path, old.replace(digest.encode(), b"0" * 64))
            self.assertIn(message, self.errors(self.hygiene.check_evidence))
        write(path, old)
        write(os.path.join(self.pack, "rust_src", "src", "more.rs"), b"")
        self.assertIn("more.rs", self.errors(self.hygiene.check_extract_lock))

    def test_the_upstream_files_are_compared(self):
        with open(os.path.join(self.pack, "spec", "extract.lock"), "rb") as fh:
            upstream = json.loads(fh.read().decode("utf-8"))["source"]["upstream_files"]
        for name in upstream:
            write(os.path.join(self.tmp, "terrio", *name.split("/")), b"something else\n")
        self.assertEqual(self.errors(self.hygiene.check_upstream_segments, None), "")
        found = self.errors(self.hygiene.check_upstream_segments, os.path.join(self.tmp, "terrio"))
        for name in upstream:
            self.assertIn("upstream %s has sha256" % name, found)
            self.assertIn("upstream %s does not have the locked git blob id" % name, found)
        self.assertEqual(found.count("is not the upstream text"), 9)


class MutationVerdicts(unittest.TestCase):
    """scripts/mutation_check.py counts a change as rejected only if a test of its module fails."""

    TESTS = {"huffman::tests::a", "huffman::tests::b", "tiff_predictor::tests::c"}

    def setUp(self):
        self.check = load(os.path.join(PACK, "scripts", "mutation_check.py"), "mutation_under_test")

    def output(self, failed=(), tests=None, summary=True):
        tests = sorted(self.TESTS if tests is None else tests)
        lines = ["test %s ... %s" % (name, "FAILED" if name in failed else "ok") for name in tests]
        if summary:
            lines.append("test result: %s. %d passed; %d failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.1s"
                         % ("FAILED" if failed else "ok", len(tests) - len(failed), len(failed)))
        return "\n".join(["running %d tests" % len(tests), *lines, ""])

    def test_verdict_on_one_run(self):
        a, c, out = "huffman::tests::a", "tiff_predictor::tests::c", self.output
        for code, text, verdict in (
                (0, out(), "passes"),
                (101, out([a]), "rejected"),
                (101, out([a, c]), "rejected"),
                (101, out([c]), "fails elsewhere"),
                (1, "error: could not run the program", "broken run"),
                (101, out([a], summary=False), "broken run"),  # died before the end
                (101, out(), "broken run"),  # every test passed, and still an error code
                (0, out([a]), "broken run"),
                (101, out([a]).replace("1 failed", "2 failed"), "broken run"),
                (101, out([a]) + out([a]), "broken run"),
                (0, out(tests=[a]), "broken run"),  # some tests did not run
                (0, out(tests=[]), "ran no tests")):
            with self.subTest(code=code, text=text):
                self.assertEqual(self.check.judge(code, text, "huffman", self.TESTS)[0], verdict)

    def test_verdict_on_a_build(self):
        program = json.dumps({"reason": "compiler-artifact", "executable": "t", "profile": {"test": True}})
        library = json.dumps({"reason": "compiler-artifact", "executable": None, "profile": {"test": False}})
        error = json.dumps({"reason": "compiler-message", "message": {"level": "error"}})
        for code, lines, expected in ((0, [library, program], ("", "t")), (101, [error], ("does not compile", None)),
                                      (101, [], ("broken build", None)), (0, [library], ("broken build", None)),
                                      (0, [program, program], ("broken build", None))):
            self.assertEqual(self.check.built_tests(code, "\n".join(lines)), expected)

    def test_exit_code(self):
        for baseline, verdicts, code in (
                ("passes", ["rejected", "rejected"], 0),
                ("passes", ["rejected", "passes"], 1),
                ("passes", ["rejected", "fails elsewhere"], 1),
                ("passes", ["rejected", "pattern found 0 times"], 1),
                ("rejected", ["not tried"], 1),
                ("broken build", ["not tried"], 2),
                *(("passes", ["rejected", trouble], 2) for trouble in self.check.NO_ANSWER)):
            with self.subTest(baseline=baseline, verdicts=verdicts):
                got, line = self.check.summary(baseline, verdicts)
                self.assertEqual((got, "PASS" in line), (code, code == 0))

    def test_every_change_applies_to_the_present_mirrors(self):
        self.assertEqual(len(set(self.check.MUTATIONS)), len(self.check.MUTATIONS))
        for name, old, new in self.check.MUTATIONS:
            with open(os.path.join(PACK, "rust_src", *name.split("/")), encoding="utf-8", newline="") as fh:
                text = fh.read()
            self.assertEqual(text.count(old), 1, old)
            self.assertNotEqual(old, new)


class ExternalCalls(unittest.TestCase):
    """scripts/external_calls.py reads only the locked .llbc and never guesses."""

    def setUp(self):
        self.calls = load(os.path.join(PACK, "scripts", "external_calls.py"), "external_calls_under_test")

    def test_refuses_another_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "terrio_codec.llbc")
            write(path, b"{}")
            with contextlib.redirect_stderr(io.StringIO()) as err:
                self.assertEqual(self.calls.main([path, "--check"]), 1)
        self.assertIn("not the .llbc of spec/extract.lock", err.getvalue())

    def test_unknown_content_is_an_error(self):
        empty = {"crate_name": "terrio_codec", "fun_decls": [], "type_decls": [], "trait_decls": [], "trait_impls": []}
        with self.assertRaises(self.calls.Unexpected):  # the two functions without a model are not called
            self.calls.report(json.dumps({"translated": empty}).encode("utf-8"))
        with self.assertRaises(self.calls.Unexpected):
            self.calls.callees([{"func": {"Regular": {"kind": {"Trait": [0, 0]}}}}], set())
        with self.assertRaises(self.calls.Unexpected):
            self.calls.Names(empty).type({"DynTrait": []}, {"types": [], "consts": []})


if __name__ == "__main__":
    unittest.main()
