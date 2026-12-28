#!/usr/bin/env python3
"""Re-extract `rust_src/` with the pinned Charon -> Aeneas pipeline and require a byte-identical
result (FloodProofs `L1-code` pack `domains/terrio_codec_l1code`).

Stdlib only. Run as `python3 -I -B scripts/regen_extract.py --aeneas-bin DIR` on Linux x86_64
(the extractor has no Windows build), with `rustup` toolchain `nightly-2026-11-25` installed
(components `rustc-dev`, `llvm-tools`, `rust-src`). `DIR` is the unpacked Aeneas release
tarball, which bundles the matching `charon`. Every pin, flag and expected hash is read from
`spec/extract.lock`; nothing is hard-coded here.

Where it works: every run creates one new private directory, in the system's temporary directory
or in the existing directory given as `--work`, copies `rust_src/` into it and extracts there. A
`--work` that is this package, its `rust_src/`, or anything inside them is refused (also through a
symlink or a mount). The run writes to and deletes nothing outside the directory it created; it
removes that one at the end unless `--keep` is given.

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


class WorkDirError(Exception):
    """The requested scratch location cannot be used safely."""


def same_or_inside(path: str, root: str) -> bool:
    """Is the existing directory `path` the directory `root` or below it?

    Compares file identities on the way up, so that a symlink, a mount, a junction or the letter
    case of a name does not hide an overlap."""
    here = os.path.realpath(path)
    while True:
        if os.path.samefile(here, root):
            return True
        above = os.path.dirname(here)
        if above == here:
            return False
        here = above


def create_work_dir(parent: str | None) -> tuple[str, tuple[int, int]]:
    """Create this run's private directory; return its real path and its identity.

    The directory is new and empty, so it cannot contain the source; the parent check makes sure
    that the source does not contain it."""
    base = tempfile.gettempdir() if parent is None else parent
    if not os.path.isdir(base):
        raise WorkDirError("%s %s is not an existing directory"
                           % ("the temporary directory" if parent is None else "--work", base))
    base = os.path.realpath(base)
    for source in (PACK, os.path.join(PACK, "rust_src")):
        if same_or_inside(base, source):
            raise WorkDirError("%s is inside the source it would be checking (%s); "
                               "choose a directory outside the package" % (base, source))
    work = tempfile.mkdtemp(prefix="l1code-regen-", dir=base)
    st = os.lstat(work)
    return work, (st.st_dev, st.st_ino)


def remove_work_dir(work: str, identity: tuple[int, int]) -> bool:
    """Remove the directory that `create_work_dir` made, and only if it is still that directory."""
    try:
        st = os.lstat(work)
    except OSError:
        return True
    if (st.st_dev, st.st_ino) != identity or os.path.islink(work):
        print("NOT removed: %s is no longer the directory that this run created" % work, file=sys.stderr)
        return False
    shutil.rmtree(work, ignore_errors=True)
    if os.path.lexists(work):
        print("note: %s could not be removed completely" % work, file=sys.stderr)
        return False
    return True


def sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run(cmd: list[str], cwd: str, env: dict, where: str) -> tuple[int, str]:
    """Run `cmd` in `cwd`; `where` names that directory in the log, which so holds no local path."""
    print("+ (cd %s && %s)" % (where, " ".join(cmd)), flush=True)
    r = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = ANSI.sub("", r.stdout.decode("utf-8", "replace"))
    sys.stdout.write(text if text.endswith("\n") or not text else text + "\n")
    return r.returncode, text


def fail(failures: list[str]) -> int:
    print("\n".join("FAIL: " + f for f in failures), file=sys.stderr)
    return 1


def extract_and_compare(work: str, lock: dict, env: dict) -> list[str]:
    """Copy `rust_src/` into the private directory `work`, extract there, compare every output."""
    failures: list[str] = []
    crate = os.path.join(work, "rust_src")
    # `work` is new and empty; copytree refuses to write into an existing directory.
    shutil.copytree(os.path.join(PACK, "rust_src"), crate, ignore=shutil.ignore_patterns("target"))
    # 3. Charon, then Aeneas, exactly as locked (relative paths from the lock).
    rc, charon_out = run(lock["commands"]["charon"], crate, env, "<work>/rust_src")
    if rc != 0:
        failures.append("charon exited %d" % rc)
    llbc = os.path.join(crate, *lock["outputs"]["llbc"]["path"].split("/"))
    if rc == 0:
        rc, aeneas_out = run(lock["commands"]["aeneas"], crate, env, "<work>/rust_src")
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
    return failures


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--aeneas-bin", help="directory with `aeneas` and its bundled `charon`")
    ap.add_argument("--work", metavar="DIR",
                    help="existing directory, outside this package, in which the run creates its own private "
                         "directory (default: the system's temporary directory); nothing already in DIR is touched")
    ap.add_argument("--keep", action="store_true", help="keep the private directory and print its name")
    args = ap.parse_args(argv)
    if not args.aeneas_bin:
        ap.error("--aeneas-bin is required")

    lock_path = os.path.join(PACK, "spec", "extract.lock")
    with open(lock_path, "rb") as fh:
        lock = json.loads(fh.read().decode("utf-8"))
    print("%s  spec/extract.lock" % sha256(lock_path))
    failures: list[str] = []

    env = dict(os.environ)
    env["PATH"] = os.path.abspath(args.aeneas_bin) + os.pathsep + env.get("PATH", "")
    env["RUSTUP_TOOLCHAIN"] = lock["toolchain"]["rustc_toolchain"]
    env.pop("CARGO_TARGET_DIR", None)

    # 1. Tool versions.
    for tool, key in (("charon", "charon_version_line"), ("aeneas", "aeneas_version_line")):
        cmd = ["charon", "version"] if tool == "charon" else ["aeneas", "-version"]
        rc, out = run(cmd, PACK, env, "<package>")
        line = out.strip().splitlines()[-1].strip() if out.strip() else ""
        if rc != 0 or line != lock["toolchain"][key]:
            failures.append("%s version %r != lock %r" % (tool, line, lock["toolchain"][key]))
    if failures:
        return fail(failures)

    # 2. Source pins.
    for rel, want in lock["source"]["files"].items():
        got = sha256(os.path.join(PACK, *rel.split("/")))
        print("%s  %s" % (got, rel))
        if got != want:
            failures.append("source %s sha256 %s != lock %s" % (rel, got, want))
    if failures:
        return fail(failures)

    # 3 and 4, in a directory that this run creates and removes.
    try:
        work, identity = create_work_dir(args.work)
    except WorkDirError as err:
        return fail([str(err)])
    try:
        failures = extract_and_compare(work, lock, env)
    finally:
        if args.keep:
            print("kept: %s" % work)
        else:
            remove_work_dir(work, identity)

    if failures:
        return fail(failures)
    print("regen-extract: PASS (byte-identical .llbc, Types.lean, Funs.lean, FunsExternal_Template.lean;"
          " 0 fail-closed messages)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
