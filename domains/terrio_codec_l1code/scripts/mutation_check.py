#!/usr/bin/env python3
"""Do the Rust tests notice a wrong lowered mirror? (`domains/terrio_codec_l1code`, stdlib only)

The theorems are about `rust_src/src/*/lowered.rs`, and only `cargo test` ties those files to
terrio's text. This script applies one small change at a time to a copy of the crate and requires
`cargo test --release` to reject each. It proves nothing: it shows that the tests are not blind to
these 23 changes.

    python -I -B scripts/mutation_check.py [--jobs N] [--work DIR]

Exit 0 iff the unchanged crate passes and every changed one fails to pass.
"""
from __future__ import annotations

import argparse
import os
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
    (HUFF, "while j > 0 && slice[j - 1] > key {", "while j > 1 && slice[j - 1] > key {"),
    (HUFF, "let mask = (1u32 << len) - 1;", "let mask = 1u32 << len;"),
    (HUFF, "== len && codewords[sym] == prefix", "== len || codewords[sym] == prefix"),
    (PRED, "&c.wrapping_sub(p).to_le_bytes()", "&p.wrapping_sub(c).to_le_bytes()"),
    (PRED, "(s >> (8 * b)) as u8", "(s >> (8 * ($n - 1 - b))) as u8"),
    (PRED, "row[i] = src[i].wrapping_sub(src[i - at]);", "row[i] = src[i].wrapping_sub(src[i - 1]);"),
    (PRED, "let at = stride.min(row_len);", "let at = stride.min(row_len.max(1) - 1);"),
    (PRED, "&cur.wrapping_add(prev).to_le_bytes()", "&cur.wrapping_add(prev).to_be_bytes()"),
    (PRED, "sums[b] = before;", "sums[b] = 0;"),
    (PRED, "        o.reverse();\n", ""),
    (PRED, "<$t>::from_be_bytes(plane_bytes::<$n>(tmp, wc, v))",
     "<$t>::from_le_bytes(plane_bytes::<$n>(tmp, wc, v))"),
    (PRED, "if spp == 1 && matches!(size, 2 | 4 | 8) {", "if spp <= 2 && matches!(size, 2 | 4 | 8) {"),
    (PRED, "tmp[i] = r[i].wrapping_add(tmp[i - spp]);", "tmp[i] = r[i].wrapping_add(tmp[i - 1]);"),
    (PRED, "if predictor < 2 || row_len == 0 {", "if predictor < 1 || row_len == 0 {"),
    (PRED, "for c in 0..data.len() / row {\n                decode_row2(",
     "for c in 0..data.len().div_ceil(row) {\n                decode_row2("),
]


def run_tests(crate: str, target: str) -> tuple[str, list[str]]:
    """`passes`, `rejected`, `hangs` or `does not compile`, and the tests that failed."""
    env = dict(os.environ, CARGO_TARGET_DIR=target)
    try:
        r = subprocess.run(["cargo", "test", "--release", "-q"], cwd=crate, env=env, timeout=300,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except subprocess.TimeoutExpired:
        return "hangs", []
    text = r.stdout.decode("utf-8", "replace")
    if r.returncode == 0:
        return "passes", []
    if "could not compile" in text:
        return "does not compile", []
    return "rejected", sorted({ln.split("::")[-1].strip() for ln in text.splitlines()
                               if ln.startswith("    ") and "::tests::" in ln})


def worker(k: int, jobs: int, work: str) -> list[tuple[str, str, list[str]]]:
    crate, target, out = os.path.join(work, "crate%d" % k), os.path.join(work, "target%d" % k), []
    shutil.copytree(os.path.join(PACK, "rust_src"), crate, ignore=shutil.ignore_patterns("target"))
    if k == 0:
        out.append(("unchanged crate",) + run_tests(crate, target))
    for name, old, new in MUTATIONS[k::jobs]:
        path = os.path.join(crate, *name.split("/"))
        with open(path, encoding="utf-8", newline="") as fh:
            text = fh.read()
        title = "%s: %s -> %s" % (name, old.strip().split("\n")[0], new.strip().split("\n")[0] or "(deleted)")
        if text.count(old) != 1:
            out.append((title, "pattern found %d times" % text.count(old), []))
            continue
        with open(path, "w", encoding="utf-8", newline="") as fh:
            fh.write(text.replace(old, new))
        out.append((title,) + run_tests(crate, target))
        with open(path, "w", encoding="utf-8", newline="") as fh:
            fh.write(text)
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--work", help="empty scratch directory (default: a fresh temporary directory)")
    args = ap.parse_args(argv)
    with tempfile.TemporaryDirectory(prefix="mutation-check-") as tmp:
        work = args.work or tmp
        with ThreadPoolExecutor(args.jobs) as pool:
            rows = [r for rs in pool.map(lambda k: worker(k, args.jobs, work), range(args.jobs)) for r in rs]
    good = 0
    for title, verdict, failed in rows:
        want = ("passes",) if title == "unchanged crate" else ("rejected", "hangs")
        good += verdict in want
        print("%-4s %-10s %s%s" % ("ok" if verdict in want else "BAD", verdict, title,
                                   "  [%s]" % ", ".join(failed) if failed else ""))
    print("mutation_check: %s (%d of %d as expected)" % ("PASS" if good == len(rows) else "FAIL", good, len(rows)))
    return 0 if good == len(rows) == len(MUTATIONS) + 1 else 1


if __name__ == "__main__":
    sys.exit(main())
