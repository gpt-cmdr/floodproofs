#!/usr/bin/env python3
"""`L1-code` hygiene checks for `domains/terrio_codec_l1code` (stdlib only; run with `python -I -B`).

Checks (each failure is reported; exit 1 if any):
  (i)    no `F32` / `F64` / `Float` token in the machine-extracted files, the core model file or
         the Aeneas template, and no `f32` / `f64` type in the Rust sources other than the tests
         (comments are stripped first);
  (ii)   no hole (`sorry`, `admit`), no `axiom` and no way around the kernel (`native_decide`,
         `bv_decide`, `skipKernelTC`, `implemented_by`, `extern`, `unsafe`) in any Lean file of the
         package, comments stripped. Two exceptions: the frozen statements in `Challenge/` end in
         `sorry` by design, and the machine-written template, which is not built, declares axioms;
  (iii)  `FunsExternal.lean` defines, as `def`, exactly the names the machine-generated
         `spec/generated/FunsExternal_Template.lean` declares as `axiom`, with identical
         `@[rust_fun "..."]` patterns, and declares nothing else except the helpers listed in
         `MODEL_HELPERS`;
  (iv)   with `--axioms-from FILE` (or `--run-lake`): the output of `spec/PrintAxioms.lean` holds
         exactly one entry for each `comparator.json` theorem and nothing else, and every entry
         lists a subset of `[propext, Classical.choice, Quot.sound]`; `spec/PrintAxioms.lean`
         names exactly the `comparator.json` theorems;
  (v)    `spec/SHA256SUMS.txt` is LF-only, every listed file matches, no listed file contains a
         CR byte, and the list covers the mandatory frozen set (toolchain pins, Rust source,
         extract lock, extracted Lean, template, Spec/, Challenge, comparator, headline list,
         extraction records);
  (vi)   `spec/extract.lock` pins the same SHA-256 for the Rust sources and the extracted
         files as are on disk, and leaves out no file of `rust_src/`;
  (vii)  every `// >>> upstream PATH lines A-B` ... `// <<< upstream` segment of the files in
         `UPSTREAM_TEXT` has the path, line range and SHA-256 pinned in `spec/extract.lock`, and
         no pinned segment is missing; with `--upstream-root DIR` (a checkout of `opengeos/terrio`
         at the locked commit) each upstream file has the locked SHA-256 and git blob id, and each
         segment equals its lines A-B byte for byte;
  (viii) the extraction records in `evidence/` are about the locked inputs and outputs.
"""
from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import re
import subprocess
import sys

PACK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = "FloodProofsTerrioCodec"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MANDATORY_FROZEN = [
    "lean-toolchain",
    "lake-manifest.json",
    "lakefile.toml",
    "rust_src/src/lib.rs",
    "rust_src/src/huffman.rs",
    "rust_src/src/huffman/lowered.rs",
    "rust_src/src/huffman/tests.rs",
    "rust_src/src/tiff_predictor.rs",
    "rust_src/src/tiff_predictor/lowered.rs",
    "rust_src/src/tiff_predictor/tests.rs",
    "rust_src/src/tiff_predictor/tests/terrio_fallible.rs",
    "rust_src/Cargo.toml",
    "rust_src/Cargo.lock",
    "spec/extract.lock",
    "spec/generated/FunsExternal_Template.lean",
    "spec/PrintAxioms.lean",
    "spec/headline.txt",
    "comparator.json",
    "Challenge.lean",
    LIB + "/Extracted/Types.lean",
    LIB + "/Extracted/Funs.lean",
    LIB + "/Extracted/FunsExternal.lean",
    "evidence/external_calls.txt",
    "evidence/extraction_1.txt",
    "evidence/extraction_2.txt",
    "evidence/upstream_text_probes.txt",
]
FROZEN_GLOBS = [LIB + "/Spec/*.lean", "Challenge/*.lean"]
# The Rust that the theorems or the comparison with upstream rest on (the tests are not extracted).
NON_TEST_RUST = ["lib.rs", "huffman.rs", "huffman/lowered.rs", "tiff_predictor.rs", "tiff_predictor/lowered.rs"]
UPSTREAM_TEXT = ["rust_src/src/huffman.rs", "rust_src/src/tiff_predictor.rs",
                 "rust_src/src/tiff_predictor/tests/terrio_fallible.rs"]
TEMPLATE = "spec/generated/FunsExternal_Template.lean"
# Definitions that `FunsExternal.lean` adds to the names of the template.
MODEL_HELPERS = {"core.slice.Slice.sort_unstable.le"}


def rel(path: str) -> str:
    return os.path.relpath(path, PACK).replace(os.sep, "/")


def read(path: str) -> str:
    with open(path, "rb") as fh:
        return fh.read().decode("utf-8")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_lean_comments(text: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments (keeps newlines) and
    string literals' contents are kept (attribute patterns live there)."""
    out, i, n, depth, in_str = [], 0, len(text), 0, False
    while i < n:
        c, c2 = text[i], text[i:i + 2]
        if in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
        elif depth == 0 and c2 == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif c2 == "/-":
            depth += 1
            i += 2
        elif depth > 0 and c2 == "-/":
            depth -= 1
            i += 2
        elif depth > 0:
            if c == "\n":
                out.append("\n")
            i += 1
        else:
            if c == '"':
                in_str = True
            out.append(c)
            i += 1
    return "".join(out)


def strip_rust_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    return "\n".join(line.split("//", 1)[0] for line in text.splitlines())


def lean_files(sub: str) -> list[str]:
    return sorted(glob.glob(os.path.join(PACK, *sub.split("/"), "**", "*.lean"), recursive=True))


def check_floats(errors: list[str]) -> None:
    targets = lean_files(LIB + "/Extracted") + [os.path.join(PACK, *TEMPLATE.split("/"))]
    tok = re.compile(r"\b(F32|F64|Float|Float32|Float64)\b")
    for path in targets:
        for n, line in enumerate(strip_lean_comments(read(path)).splitlines(), 1):
            if tok.search(line):
                errors.append("(i) float token in %s:%d: %s" % (rel(path), n, line.strip()))
    for name in NON_TEST_RUST:
        rs = os.path.join(PACK, "rust_src", "src", *name.split("/"))
        for n, line in enumerate(strip_rust_comments(read(rs)).splitlines(), 1):
            if re.search(r"\bf(32|64)\b", line):
                errors.append("(i) float type in %s:%d: %s" % (rel(rs), n, line.strip()))


def strip_lean_strings(line: str) -> str:
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', line)


def check_banned(errors: list[str]) -> None:
    def word(names: str) -> re.Pattern:
        return re.compile(r"(?:^|[^A-Za-z0-9_'])(%s)(?:[^A-Za-z0-9_']|$)" % names)

    hole, axiom = word("sorry|admit"), word("axiom")
    bypass = word("native_decide|bv_decide|skipKernelTC|implemented_by|extern|unsafe")
    for sub in ("Proof", "Witness", "Spec", "Extracted"):
        if not lean_files(LIB + "/" + sub):
            errors.append("(ii) no .lean files under %s/%s" % (LIB, sub))
    for path in sorted(glob.glob(os.path.join(PACK, "*.lean"))) + [f for d in (LIB, "Challenge", "spec") for f in lean_files(d)]:
        name = rel(path)
        rules = [bypass] + [hole] * (not name.startswith("Challenge/")) + [axiom] * (name != TEMPLATE)
        for n, line in enumerate(strip_lean_comments(read(path)).splitlines(), 1):
            for m in (rule.search(strip_lean_strings(line)) for rule in rules):
                if m:
                    errors.append("(ii) `%s` in %s:%d: %s" % (m.group(1), name, n, line.strip()))


DECL_RE = re.compile(r'@\[rust_fun\s+"([^"]+)"\]\s*(axiom|def)\s+([A-Za-z_][A-Za-z0-9_.\']*)', re.S)
ANY_DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                         r"(axiom|def|abbrev|opaque|theorem|lemma|instance|structure|class|inductive|example)\b"
                         r"\s*([A-Za-z_][A-Za-z0-9_.']*)?", re.M)


def template_names() -> dict[str, str]:
    text = strip_lean_comments(read(os.path.join(PACK, *TEMPLATE.split("/"))))
    return {name: pat for pat, kind, name in DECL_RE.findall(text) if kind == "axiom"}


def check_funs_external(errors: list[str]) -> None:
    tmpl = template_names()
    text = strip_lean_comments(read(os.path.join(PACK, LIB, "Extracted", "FunsExternal.lean")))
    defs = {}
    for pat, kind, name in DECL_RE.findall(text):
        if kind != "def":
            errors.append("(iii) FunsExternal.lean declares %s as %s, not def" % (name, kind))
        defs[name] = pat
    if not tmpl:
        errors.append("(iii) template declares no axioms (unexpected; re-check the extraction)")
    for name, pat in sorted(tmpl.items()):
        if name not in defs:
            errors.append("(iii) template axiom %s has no definition in FunsExternal.lean" % name)
        elif defs[name] != pat:
            errors.append("(iii) rust_fun pattern of %s differs from the template" % name)
    for name in sorted(set(defs) - set(tmpl)):
        errors.append("(iii) FunsExternal.lean defines %s, which the template does not declare" % name)
    for kind, name in ANY_DECL_RE.findall(text):
        if kind != "def" or (name not in defs and name not in MODEL_HELPERS):
            errors.append("(iii) FunsExternal.lean declares %s %s, which is neither in the template "
                          "nor in MODEL_HELPERS" % (kind, name or "(unnamed)"))


AX_ENTRY = re.compile(r"^'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)


def comparator_names() -> list[str]:
    with open(os.path.join(PACK, "comparator.json"), "rb") as fh:
        data = json.loads(fh.read().decode("utf-8"))
    return list(data["theorem_names"])


def check_print_axioms_file(errors: list[str]) -> None:
    text = strip_lean_comments(read(os.path.join(PACK, "spec", "PrintAxioms.lean")))
    listed = re.findall(r"^\s*#print\s+axioms\s+(\S+)", text, flags=re.M)
    want = comparator_names()
    if sorted(listed) != sorted(want) or len(set(listed)) != len(listed):
        errors.append("(iv) spec/PrintAxioms.lean must name exactly the comparator.json theorems "
                      "(missing %r, extra %r)" % (sorted(set(want) - set(listed)), sorted(set(listed) - set(want))))


def check_axiom_log(errors: list[str], log: str) -> list[str]:
    """Judges every entry of the log, also a second one for the same theorem."""
    log, seen, report = log.replace("\r\n", "\n"), [], []
    for m in AX_ENTRY.finditer(log):
        axioms = [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]
        seen.append(m.group(1))
        report.append("%s: [%s]" % (m.group(1), ", ".join(axioms)))
        if not set(axioms) <= ALLOWED_AXIOMS:
            errors.append("(iv) %s depends on %r" % (m.group(1), sorted(set(axioms) - ALLOWED_AXIOMS)))
    want = comparator_names()
    for name in sorted(set(want) | set(seen)):
        if name not in want:
            errors.append("(iv) the axiom log has an entry for %s, which comparator.json does not list" % name)
        elif seen.count(name) != 1:
            errors.append("(iv) the axiom log has %d entries for %s" % (seen.count(name), name))
    rest = " ".join(AX_ENTRY.sub("", log).split())
    if rest:
        errors.append("(iv) the axiom log holds something else: %s" % rest[:300])
    return report


def check_sha256sums(errors: list[str]) -> None:
    path = os.path.join(PACK, "spec", "SHA256SUMS.txt")
    with open(path, "rb") as fh:
        raw = fh.read()
    if b"\r" in raw:
        errors.append("(v) spec/SHA256SUMS.txt contains CR bytes (must be LF-only)")
    listed = {}
    for n, line in enumerate(raw.decode("utf-8").splitlines(), 1):
        if not line.strip():
            continue
        m = re.fullmatch(r"([0-9a-f]{64}) [ *](\S+)", line)
        if not m:
            errors.append("(v) malformed SHA256SUMS.txt line %d: %r" % (n, line))
            continue
        listed[m.group(2)] = m.group(1)
    for name, want in sorted(listed.items()):
        fpath = os.path.join(PACK, *name.split("/"))
        if not os.path.isfile(fpath):
            errors.append("(v) %s listed in SHA256SUMS.txt is missing" % name)
            continue
        with open(fpath, "rb") as fh:
            data = fh.read()
        if b"\r" in data:
            errors.append("(v) %s contains CR bytes (check .gitattributes / core.autocrlf)" % name)
        if sha256_bytes(data) != want:
            errors.append("(v) %s does not match spec/SHA256SUMS.txt" % name)
    required = list(MANDATORY_FROZEN)
    for g in FROZEN_GLOBS:
        required += [rel(p) for p in sorted(glob.glob(os.path.join(PACK, *g.split("/"))))]
    for name in required:
        if name not in listed:
            errors.append("(v) mandatory frozen file %s is not in spec/SHA256SUMS.txt" % name)


def extract_lock() -> dict:
    return json.loads(read(os.path.join(PACK, "spec", "extract.lock")))


def check_extract_lock(errors: list[str]) -> None:
    lock = extract_lock()
    crate = {rel(p) for p in glob.glob(os.path.join(PACK, "rust_src", "src", "**", "*.rs"), recursive=True)}
    crate |= {"rust_src/Cargo.toml", "rust_src/Cargo.lock"}
    if set(lock["source"]["files"]) != crate:
        errors.append("(vi) spec/extract.lock does not list exactly the files of rust_src/: %r"
                      % sorted(set(lock["source"]["files"]) ^ crate))
    for name, want in lock["source"]["files"].items():
        with open(os.path.join(PACK, *name.split("/")), "rb") as fh:
            if sha256_bytes(fh.read()) != want:
                errors.append("(vi) %s does not match spec/extract.lock" % name)
    for _gen, spec in lock["outputs"]["lean"].items():
        with open(os.path.join(PACK, *spec["committed"].split("/")), "rb") as fh:
            if sha256_bytes(fh.read()) != spec["sha256"]:
                errors.append("(vi) %s does not match spec/extract.lock" % spec["committed"])


SEG_OPEN = re.compile(r"^// >>> upstream (\S+) lines (\d+)-(\d+)$")
SEG_CLOSE = "// <<< upstream"


def upstream_segments(errors: list[str], name: str) -> list[tuple[str, int, int, list[str]]]:
    """Parse the verbatim segments of one Rust file: (upstream path, a, b, lines)."""
    lines = read(os.path.join(PACK, *name.split("/"))).split("\n")
    segs, i, n = [], 0, len(lines)
    while i < n:
        m = SEG_OPEN.match(lines[i])
        if not m:
            if lines[i].startswith(("// >>>", "// <<<")):
                errors.append("(vii) %s:%d: stray or malformed segment marker" % (name, i + 1))
            i += 1
            continue
        path, a, b = m.group(1), int(m.group(2)), int(m.group(3))
        j, body = i + 1, []
        while j < n and lines[j] != SEG_CLOSE:
            body.append(lines[j])
            j += 1
        if j >= n:
            errors.append("(vii) %s: segment %s %d-%d is not closed" % (name, path, a, b))
        if len(body) != b - a + 1:
            errors.append("(vii) %s: segment %s %d-%d has %d lines" % (name, path, a, b, len(body)))
        segs.append((path, a, b, body))
        i = j + 1
    return segs


def check_upstream_segments(errors: list[str], upstream_root: str | None) -> None:
    source, upstream = extract_lock()["source"], {}
    if upstream_root:
        for path, spec in source["upstream_files"].items():
            with open(os.path.join(upstream_root, *path.split("/")), "rb") as fh:
                data = fh.read()
            if sha256_bytes(data) != spec["sha256"]:
                errors.append("(vii) upstream %s has sha256 %s, not the locked one" % (path, sha256_bytes(data)))
            if hashlib.sha1(b"blob %d\0" % len(data) + data, usedforsecurity=False).hexdigest() != spec["blob"]:
                errors.append("(vii) upstream %s does not have the locked git blob id" % path)
            upstream[path] = data.decode("utf-8").split("\n")
    for name in UPSTREAM_TEXT:
        segs = upstream_segments(errors, name)
        got = [{"path": path, "lines": "%d-%d" % (a, b),
                "sha256": sha256_bytes(("\n".join(body) + "\n").encode("utf-8"))} for path, a, b, body in segs]
        if got != source["verbatim_segments"].get(name):
            errors.append("(vii) the upstream segments of %s differ from spec/extract.lock: %r" % (name, got))
        for path, a, b, body in segs:
            if upstream_root and upstream.get(path, [])[a - 1:b] != body:
                errors.append("(vii) %s: segment %s %d-%d is not the upstream text" % (name, path, a, b))


def check_evidence(errors: list[str]) -> None:
    lock = extract_lock()
    llbc = lock["outputs"]["llbc"]
    want = {name.split("/", 1)[1]: digest for name, digest in lock["source"]["files"].items() if "/tests" not in name}
    want.update({name: spec["sha256"] for name, spec in lock["outputs"]["lean"].items()}, **{llbc["path"]: llbc["sha256"]})
    for name in ("evidence/extraction_1.txt", "evidence/extraction_2.txt"):
        got = re.findall(r"^(?:#   )?([0-9a-f]{64})  (\S+)", read(os.path.join(PACK, *name.split("/"))), re.M)
        if sorted((path, digest) for digest, path in got) != sorted(want.items()):
            errors.append("(viii) %s is not about the inputs and outputs in spec/extract.lock" % name)
    if read(os.path.join(PACK, "evidence", "external_calls.txt")).split("\n")[1] != llbc["sha256"]:
        errors.append("(viii) evidence/external_calls.txt is not about the .llbc in spec/extract.lock")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="L1-code hygiene checks for domains/terrio_codec_l1code")
    ap.add_argument("--axioms-from", help="file holding the output of `lake env lean spec/PrintAxioms.lean`")
    ap.add_argument("--run-lake", action="store_true",
                    help="run `lake env lean spec/PrintAxioms.lean` in the pack (needs a built pack)")
    ap.add_argument("--upstream-root", help="a checkout of opengeos/terrio at the locked commit")
    args = ap.parse_args(argv)

    errors: list[str] = []
    check_floats(errors)
    check_banned(errors)
    check_funs_external(errors)
    check_print_axioms_file(errors)
    check_sha256sums(errors)
    check_extract_lock(errors)
    check_upstream_segments(errors, args.upstream_root)
    check_evidence(errors)

    report: list[str] = []
    log = None
    if args.axioms_from:
        with open(args.axioms_from, "rb") as fh:
            log = fh.read().decode("utf-8", "replace")
    elif args.run_lake:
        r = subprocess.run(["lake", "env", "lean", "spec/PrintAxioms.lean"], cwd=PACK, stdout=subprocess.PIPE)
        log = r.stdout.decode("utf-8", "replace")
        if r.returncode != 0:
            errors.append("(iv) `lake env lean spec/PrintAxioms.lean` exited %d" % r.returncode)
    if log is not None:
        report = check_axiom_log(errors, log)

    for line in report:
        print("axioms  " + line)
    checks = "i-viii" if log is not None else "i-iii, v-viii (pass --axioms-from or --run-lake for iv)"
    if args.upstream_root:
        checks += "; segments compared with the upstream files"
    if errors:
        for e in errors:
            print("FAIL " + e, file=sys.stderr)
        print("check_l1code_hygiene: %d failure(s)" % len(errors), file=sys.stderr)
        return 1
    print("check_l1code_hygiene: PASS (%s)" % checks)
    return 0


if __name__ == "__main__":
    sys.exit(main())
