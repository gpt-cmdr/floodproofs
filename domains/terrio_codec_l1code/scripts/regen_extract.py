#!/usr/bin/env python3
"""Re-extract `rust_src/` with the pinned Charon -> Aeneas pipeline and require a byte-identical
result (FloodProofs `L1-code` pack `domains/terrio_codec_l1code`).

Stdlib only. Run as `python3 -I -B scripts/regen_extract.py --aeneas-bin DIR` on Linux x86_64
(the extractor has no Windows build), with `rustup` toolchain `nightly-2026-11-25` installed
(components `rustc-dev`, `llvm-tools`, `rust-src`). `DIR` is the unpacked Aeneas release
tarball, which bundles the matching `charon`. Every pin, flag and expected hash is read from
`spec/extract.lock`; nothing is hard-coded here.

Fails closed (exit 1) when:
  * the `charon` / `aeneas` version lines differ from the lock;
  * `rust_src/` files differ from the SHA-256 in the lock;
  * Charon or Aeneas exits non-zero, or Aeneas prints any lock `fail_closed_patterns` line
    (`Generated the partial file`, `Ignoring the body of`, `[Error]`): Aeneas would otherwise
    emit an unconstrained `axiom` stub for a function it could not translate;
  * the regenerated `.llbc`, `Types.lean`, `Funs.lean` or `FunsExternal_Template.lean` is not
    byte-identical to the committed / locked copies.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

PACK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")


def sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run(cmd: list[str], cwd: str, env: dict) -> tuple[int, str]:
    print("+ (cd %s && %s)" % (os.path.relpath(cwd), " ".join(cmd)), flush=True)
    r = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = ANSI.sub("", r.stdout.decode("utf-8", "replace"))
    sys.stdout.write(text if text.endswith("\n") or not text else text + "\n")
    return r.returncode, text


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--aeneas-bin", help="directory with `aeneas` and its bundled `charon`")
    ap.add_argument("--work", help="scratch directory (default: a fresh temporary directory)")
    ap.add_argument("--keep", action="store_true", help="keep the scratch directory")
    args = ap.parse_args(argv)
    if not args.aeneas_bin:
        ap.error("--aeneas-bin is required")

    with open(os.path.join(PACK, "spec", "extract.lock"), "rb") as fh:
        lock = json.loads(fh.read().decode("utf-8"))
    failures: list[str] = []

    env = dict(os.environ)
    env["PATH"] = os.path.abspath(args.aeneas_bin) + os.pathsep + env.get("PATH", "")
    env["RUSTUP_TOOLCHAIN"] = lock["toolchain"]["rustc_toolchain"]
    env.pop("CARGO_TARGET_DIR", None)

    # 1. Tool versions.
    for tool, key in (("charon", "charon_version_line"), ("aeneas", "aeneas_version_line")):
        cmd = ["charon", "version"] if tool == "charon" else ["aeneas", "-version"]
        rc, out = run(cmd, PACK, env)
        line = out.strip().splitlines()[-1].strip() if out.strip() else ""
        if rc != 0 or line != lock["toolchain"][key]:
            failures.append("%s version %r != lock %r" % (tool, line, lock["toolchain"][key]))
    if failures:
        print("\n".join("FAIL: " + f for f in failures), file=sys.stderr)
        return 1

    # 2. Source pins.
    for rel, want in lock["source"]["files"].items():
        got = sha256(os.path.join(PACK, *rel.split("/")))
        if got != want:
            failures.append("source %s sha256 %s != lock %s" % (rel, got, want))
    if failures:
        print("\n".join("FAIL: " + f for f in failures), file=sys.stderr)
        return 1

    work = args.work or tempfile.mkdtemp(prefix="l1code-regen-")
    try:
        crate = os.path.join(work, "rust_src")
        if os.path.exists(crate):
            shutil.rmtree(crate)
        shutil.copytree(os.path.join(PACK, "rust_src"), crate,
                        ignore=shutil.ignore_patterns("target"))
        # 3. Charon, then Aeneas, exactly as locked (relative paths from the lock).
        rc, charon_out = run(lock["commands"]["charon"], crate, env)
        if rc != 0:
            failures.append("charon exited %d" % rc)
        llbc = os.path.join(crate, *lock["outputs"]["llbc"]["path"].split("/"))
        if rc == 0:
            rc, aeneas_out = run(lock["commands"]["aeneas"], crate, env)
            if rc != 0:
                failures.append("aeneas exited %d" % rc)
            for pat in lock["fail_closed_patterns"]:
                for line in (charon_out + aeneas_out).splitlines():
                    if pat in line:
                        failures.append("fail-closed pattern %r: %s" % (pat, line.strip()))
        # 4. Byte-identical outputs.
        if os.path.exists(llbc):
            got = sha256(llbc)
            print("%s  %s  (lock: %s)" % (got, lock["outputs"]["llbc"]["path"], lock["outputs"]["llbc"]["sha256"]))
            if got != lock["outputs"]["llbc"]["sha256"]:
                failures.append("llbc sha256 %s != lock %s" % (got, lock["outputs"]["llbc"]["sha256"]))
        else:
            failures.append("charon produced no %s" % lock["outputs"]["llbc"]["path"])
        for gen_rel, spec in lock["outputs"]["lean"].items():
            gen = os.path.join(crate, *gen_rel.split("/"))
            committed = os.path.join(PACK, *spec["committed"].split("/"))
            if not os.path.exists(gen):
                failures.append("aeneas produced no %s" % gen_rel)
                continue
            with open(gen, "rb") as a, open(committed, "rb") as b:
                same = a.read() == b.read()
            got = sha256(gen)
            print("%s  %s  (committed: %s)" % (got, gen_rel, spec["committed"]))
            if not same:
                failures.append("regenerated %s differs from committed %s" % (gen_rel, spec["committed"]))
            if got != spec["sha256"]:
                failures.append("regenerated %s sha256 %s != lock %s" % (gen_rel, got, spec["sha256"]))
    finally:
        if not args.keep and not args.work:
            shutil.rmtree(work, ignore_errors=True)

    if failures:
        print("\n".join("FAIL: " + f for f in failures), file=sys.stderr)
        return 1
    print("regen-extract: PASS (byte-identical .llbc, Types.lean, Funs.lean, FunsExternal_Template.lean;"
          " 0 fail-closed messages)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
