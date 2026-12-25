#!/usr/bin/env python3
"""Do the Rust tests notice a wrong lowered mirror? (`domains/terrio_codec_l1code`, stdlib only)

The theorems are about `rust_src/src/*/lowered.rs`, and only `cargo test` ties those files to
terrio's text. This script applies one small change at a time to a copy of the crate and runs its
tests. It proves nothing: it shows that the tests are not blind to the changes in `MUTATIONS`.

    python -I -B scripts/mutation_check.py [--jobs N] [--work DIR]

A change is `rejected` only if the crate compiles, the same tests run as in the unchanged crate, and
a test of the changed module fails by name. Everything else is reported as what it is: `passes`
(nobody noticed), `fails elsewhere` (only another module's tests failed), and the troubles that say
nothing about the tests: `does not compile`, `broken build`, `broken run` (no complete result, for
example because the process died), `ran no tests`, `hangs`.

Exit 0: the unchanged crate passes and every change is rejected. Exit 1: some change is not. Exit 2:
no answer for some change, or for the unchanged crate.

Works in a new private directory, in the system's temporary directory or in the existing directory
DIR (not in this package), and removes only that directory.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

PACK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HUFF, PRED = "src/huffman/lowered.rs", "src/tiff_predictor/lowered.rs"
MUTATIONS = [
    (HUFF, "if depth >= max_len {", "if depth > max_len {"),
    (HUFF, "if len_counts[depth as usize] != 0 {", "if len_counts[depth as usize] > 1 {"),
    (HUFF, "len_counts[depth as usize + 1] += 2;", "len_counts[depth as usize + 1] += 1;"),
    (HUFF, "len_counts[1] = 2;", "len_counts[1] = 1;"),
    (HUFF, "a[root_idx] &= SYMBOL_MASK;", ""),
    (HUFF, "if num_used < 2 {", "if num_used < 3 {"),
    (HUFF, "let nonzero_idx = if sym != 0 { sym } else { 1 };", "let nonzero_idx = 1; let _ = sym;"),
    (HUFF, "compute_length_counts(codewords, num_used - 2,", "compute_length_counts(codewords, num_used - 1,"),
    (HUFF, "gen_codewords(codewords, lens, &len_counts, max_len);",
     "gen_codewords(codewords, &mut lens[..freqs.len()], &len_counts, max_len);"),
    (HUFF, "while j > 0 && slice[j - 1] > key {", "while j > 1 && slice[j - 1] > key {"),
    (HUFF, "let mask = (1u32 << len) - 1;", "let mask = 1u32 << len;"),
    (HUFF, "== len && codewords[sym] == prefix", "== len || codewords[sym] == prefix"),
    (PRED, "&c.wrapping_sub(p).to_le_bytes()", "&p.wrapping_sub(c).to_le_bytes()"),
    (PRED, "(s >> (8 * b)) as u8", "(s >> (8 * ($n - 1 - b))) as u8"),
    (PRED, "row[i] = src[i].wrapping_sub(src[i - at]);", "row[i] = src[i].wrapping_sub(src[i - 1]);"),
    (PRED, "let at = stride.min(row_len);", "let at = stride.min(row_len.max(1) - 1);"),
    (PRED, "_ => unreachable!(),\n        }\n        diff_bytes(", "_ => {}\n        }\n        diff_bytes("),
    (PRED, "    let row_len = row_samples * size;\n    if predictor < 2 || row_len == 0 {\n        return;\n    }\n",
     "    if predictor < 2 {\n        return;\n    }\n    let row_len = row_samples * size;\n"
     "    if row_len == 0 {\n        return;\n    }\n"),
    (PRED, "if predictor < 2 || row_len == 0 {", "if predictor < 1 || row_len == 0 {"),
    (PRED, "let mut src = vec![0u8; row_len];", "let mut src = vec![0u8; row_len.min(buf.len())];"),
    (PRED, "&cur.wrapping_add(prev).to_le_bytes()", "&cur.wrapping_add(prev).to_be_bytes()"),
    (PRED, "sums[b] = before;", "sums[b] = 0;"),
    (PRED, "        o.reverse();\n", ""),
    (PRED, "<$t>::from_be_bytes(plane_bytes::<$n>(tmp, wc, v))",
     "<$t>::from_le_bytes(plane_bytes::<$n>(tmp, wc, v))"),
    (PRED, "if spp == 1 && matches!(size, 2 | 4 | 8) {", "if spp <= 2 && matches!(size, 2 | 4 | 8) {"),
    (PRED, "tmp[i] = r[i].wrapping_add(tmp[i - spp]);", "tmp[i] = r[i].wrapping_add(tmp[i - 1]);"),
    (PRED, "for c in 0..data.len() / row {\n                decode_row2(",
     "for c in 0..data.len().div_ceil(row) {\n                decode_row2("),
    (PRED, "let mut tmp = vec![0u8; row];", "let mut tmp = vec![0u8; row.min(data.len())];"),
    (PRED, "        3 => {\n            let wc = w * spp;", "        3.. => {\n            let wc = w * spp;"),
]
NO_ANSWER = {"does not compile", "broken build", "broken run", "ran no tests", "hangs"}
BUILD_TIMEOUT, RUN_TIMEOUT = 600, 300  # seconds; a run takes a few


def module_of(name: str) -> str:
    """The module whose tests must notice a change of this file."""
    return name.split("/")[1]


def built_tests(code: int, stdout: str) -> tuple[str, str | None]:
    """Reads `cargo test --no-run --message-format=json`: ("", test program) or (trouble, None)."""
    programs, errors = [], False
    for line in stdout.splitlines():
        try:
            m = json.loads(line)
        except ValueError:
            continue
        if not isinstance(m, dict):
            continue
        errors |= m.get("reason") == "compiler-message" and m["message"].get("level") == "error"
        if m.get("reason") == "compiler-artifact" and m.get("executable") and m["profile"].get("test"):
            programs.append(m["executable"])
    if code != 0:
        return ("does not compile" if errors else "broken build"), None
    return ("", programs[0]) if len(programs) == 1 else ("broken build", None)


TEST = re.compile(r"^test (\S+) \.\.\. (ok|FAILED|ignored)\b", re.M)
RESULT = re.compile(r"^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored;", re.M)


def judge(code: int, text: str, module: str | None, expected: set[str] | None) -> tuple[str, list[str], set[str]]:
    """The verdict on one run of the test program, the tests that failed and all that ran.

    `module` is the changed module (None: the unchanged crate), `expected` the tests that ran in the
    unchanged crate."""
    names = {"ok": [], "FAILED": [], "ignored": []}
    for name, outcome in TEST.findall(text):
        names[outcome].append(name)
    failed, ran = sorted(names["FAILED"]), set(names["ok"] + names["FAILED"])
    results = RESULT.findall(text)
    if len(results) != 1:
        return "broken run", failed, ran
    status, *numbers = results[0]
    if [int(n) for n in numbers] != [len(names[k]) for k in ("ok", "FAILED", "ignored")] \
            or not (code == 0) == (status == "ok") == (not failed):
        return "broken run", failed, ran
    if not ran:
        return "ran no tests", failed, ran
    if expected is not None and ran != expected:
        return "broken run", failed, ran
    if not failed:
        return "passes", failed, ran
    if module is not None and not any(n.startswith(module + "::tests::") for n in failed):
        return "fails elsewhere", failed, ran
    return "rejected", failed, ran


def run_tests(crate: str, target: str, module: str | None, expected: set[str] | None) -> tuple[str, list[str], set[str]]:
    env = dict(os.environ, CARGO_TARGET_DIR=target)
    try:
        b = subprocess.run(["cargo", "test", "--release", "--lib", "--no-run", "--message-format=json"], cwd=crate,
                           env=env, timeout=BUILD_TIMEOUT, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    except subprocess.TimeoutExpired:
        return "broken build", [], set()
    trouble, program = built_tests(b.returncode, b.stdout.decode("utf-8", "replace"))
    if program is None:
        sys.stderr.write(b.stderr.decode("utf-8", "replace"))
        return trouble, [], set()
    try:  # the program itself and not `cargo test`, so that a timeout stops it
        r = subprocess.run([program], cwd=crate, env=env, timeout=RUN_TIMEOUT,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except subprocess.TimeoutExpired:
        return "hangs", [], set()
    return judge(r.returncode, r.stdout.decode("utf-8", "replace").replace("\r\n", "\n"), module, expected)


def worker(k: int, jobs: int, work: str, expected: set[str]) -> list[tuple[int, str, str, list[str]]]:
    crate, target, out = os.path.join(work, "crate%d" % k), os.path.join(work, "target%d" % k), []
    if k > 0:  # `main` has made the first copy
        shutil.copytree(os.path.join(PACK, "rust_src"), crate, ignore=shutil.ignore_patterns("target"))
    for n, (name, old, new) in list(enumerate(MUTATIONS, 1))[k::jobs]:
        path = os.path.join(crate, *name.split("/"))
        with open(path, encoding="utf-8", newline="") as fh:
            text = fh.read()
        title = "%s: %s -> %s" % (name, " ".join(old.split()), " ".join(new.split()) or "(deleted)")
        if text.count(old) != 1:
            out.append((n, title, "pattern found %d times" % text.count(old), []))
            continue
        with open(path, "w", encoding="utf-8", newline="") as fh:
            fh.write(text.replace(old, new))
        verdict, failed, _ = run_tests(crate, target, module_of(name), expected)
        out.append((n, title, verdict, failed))
        with open(path, "w", encoding="utf-8", newline="") as fh:
            fh.write(text)
    return out


def summary(baseline: str, verdicts: list[str]) -> tuple[int, str]:
    """The exit code and the last line."""
    rejected, no_answer = verdicts.count("rejected"), sum(v in NO_ANSWER for v in [baseline] + verdicts)
    text = "%d of %d changes rejected by a failing test of the changed module" % (rejected, len(verdicts))
    if no_answer:
        return 2, "mutation_check: NO ANSWER (%s; %d run(s) without a result)" % (text, no_answer)
    if baseline != "passes":
        return 1, "mutation_check: FAIL (the unchanged crate does not pass its own tests)"
    return (0, "mutation_check: PASS (%s)" % text) if rejected == len(verdicts) else (1, "mutation_check: FAIL (%s)" % text)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--jobs", type=int, default=2, help="changes tried at the same time (default 2)")
    ap.add_argument("--work", metavar="DIR", help="existing directory, outside this package, for the private directory")
    args = ap.parse_args(argv)
    if args.jobs < 1:
        ap.error("--jobs must be at least 1")
    parent = os.path.realpath(args.work if args.work is not None else tempfile.gettempdir())
    if args.work == "" or not os.path.isdir(parent):
        ap.error("--work must be an existing directory")
    if os.path.normcase(os.path.join(parent, "")).startswith(os.path.normcase(os.path.join(os.path.realpath(PACK), ""))):
        ap.error("--work must not be inside the package")
    with tempfile.TemporaryDirectory(prefix="mutation-check-", dir=parent) as work:
        crate = os.path.join(work, "crate0")
        shutil.copytree(os.path.join(PACK, "rust_src"), crate, ignore=shutil.ignore_patterns("target"))
        baseline, failed, ran = run_tests(crate, os.path.join(work, "target0"), None, None)
        print("%-4s %-15s unchanged crate, %d tests%s" % ("ok" if baseline == "passes" else "BAD", baseline, len(ran),
                                                         "  [%s]" % ", ".join(failed) if failed else ""), flush=True)
        rows = []
        if baseline == "passes":
            with ThreadPoolExecutor(args.jobs) as pool:
                parts = pool.map(lambda k: worker(k, args.jobs, work, ran), range(args.jobs))
                rows = sorted(r for part in parts for r in part)
    for n, title, verdict, failed in rows:
        print("%-4s %-15s %2d %s%s" % ("ok" if verdict == "rejected" else "BAD", verdict, n, title,
                                       "  [%s]" % ", ".join(failed) if failed else ""))
    code, last = summary(baseline, [v for _, _, v, _ in rows] if rows else ["not tried"] * len(MUTATIONS))
    print(last)
    return code


if __name__ == "__main__":
    sys.exit(main())
