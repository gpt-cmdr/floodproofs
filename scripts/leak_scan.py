#!/usr/bin/env python3
"""Public hygiene, secret, internal-infrastructure, and terminology scanner.

Run before pushing or in CI:
  python scripts/leak_scan.py [--root DIR]
Exit code 0 iff 0 hits across scanned text files in the repository.

Standalone Python 3 standard-library script: uses registry_lib.scan_secrets
when available and falls back to an identical built-in scanner when copied
into a downstream repository without registry_lib.py.
"""

from __future__ import annotations

import argparse
import os
import re
import sys

DEFAULT_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# Script-dir bootstrap: sibling imports must work under `python -I -B` (isolated mode
# drops the script directory from sys.path).
_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

try:
    import registry_lib as _registry_lib
    scan_secrets = _registry_lib.scan_secrets
except ImportError:
    # The fallback is only for the standalone 4-script kit copied WITHOUT registry_lib.py.
    # Inside a full FloodProofs checkout a failed import is a real defect: never degrade silently.
    if os.path.isfile(os.path.join(_SCRIPT_DIR, "registry_lib.py")):
        raise
    _OCT = r"(?:25[0-5]|2[0-4]\d|1?\d?\d)"
    _SECRET_PATTERNS = (
        ("github-token", r"gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{22,}"),
        ("pypi-token", r"pypi-[A-Za-z0-9_-]{32,}"),
        ("aws-access-key", r"(?<![A-Z0-9])(?:AKIA|ASIA)[0-9A-Z]{16}(?![A-Z0-9])"),
        ("llm-api-key", r"(?<![A-Za-z0-9-])sk-(?:ant-|proj-)?[A-Za-z0-9_-]{32,}"),
        ("slack-token", r"xox[abprs]-[A-Za-z0-9-]{10,}"),
        ("linear-key", r"lin_api_[A-Za-z0-9]{20,}"),
        ("private-key", r"-----BEGIN [A-Z ]{0,20}PRIVATE KEY-----"),
        ("jwt", r"eyJ[A-Za-z0-9_-]{10,}\.eyJ[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}"),
        ("assigned-secret",
         r"(?i:password|passwd|secret|api[_-]?key|access[_-]?token|auth[_-]?token)"
         r"[\"']?\s{0,3}[:=]\s{0,3}[\"'][^\"'\s]{8,}[\"']"),
        ("internal-ip",
         r"(?<![\d.])(?:10(?:\." + _OCT + r"){3}"
         r"|192\.168(?:\." + _OCT + r"){2}"
         r"|172\.(?:1[6-9]|2\d|3[01])(?:\." + _OCT + r"){2}"
         r"|100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])(?:\." + _OCT + r"){2})"
         r"(?!\d|\.\d)"),
        ("credential-file",
         r"(?i:gh " + r"pat\.txt|pypi " + r"token\.txt|id_" + r"ed25519|id_" + r"rsa)"),
    )
    _SECRET_RES = tuple((name, re.compile(rx)) for name, rx in _SECRET_PATTERNS)
    _PREFILTER = re.compile(
        r"gh[pousr]_|github_pat_|pypi-|AKIA|ASIA|sk-|xox|lin_api_|-----BEGIN|eyJ"
        r"|(?i:passw|secret|api[_-]?key|token|id_" + r"ed25519|id_" + r"rsa|gh " + r"pat)"
        r"|10\.\d{1,3}\.|192\.168\.|172\.\d\d\.|100\.\d{2,3}\."
    )

    def scan_secrets(text: str) -> list[str]:
        """Return the names of the secret patterns found in *text* (never the match)."""
        if not _PREFILTER.search(text):
            return []
        return [name for name, rx in _SECRET_RES if rx.search(text)]

SKIP_DIRS = {".git", ".lake", "build", "__pycache__", ".pytest_cache", "dist"}
# A regular file named `.git` is a gitlink pointer written by `git worktree` or a submodule
# checkout (`gitdir: <absolute local path>`). Git refuses to track any path named `.git`, so it
# can never reach a commit, but it always names the local checkout path and must not be scanned.
SKIP_FILES = {".git"}
# Retired public terminology is checked in prose AND in manuscript/Lean sources (DF-M6).
PUBLIC_DOC_SUFFIXES = (".md", ".yml", ".yaml", ".tex", ".lean")

# Patterns are constructed from fragments so this scanner file never embeds forbidden tokens verbatim.
def _build_rules():
    c = "clb"
    return (
        ("internal-host", re.compile(r"\b(?:" + c + r"|" + c.upper() + r")-?(?:0[1-9]|[1-9]\d)\b")),
        ("internal-host-slug", re.compile(r"\b" + c + r"(?:12-fim-hpc|13-slurm)\b", re.I)),
        ("internal-vm-ct", re.compile(r"\b(?:VM" + "102" + r"|CT\s*" + "210" + r"|CT\s*" + "213" + r")\b")),
        ("internal-certifier", re.compile(r"\blean-" + "certifier" + r"\b", re.I)),
        ("private-local-drive", re.compile(r"(?:[GH]:\\|C:\\Users\\" + "bill" + r"|C:\\Users\\)", re.I)),
        # Forward-slash drive paths (drive letter, colon, slash) are as private as backslash ones. A single drive
        # letter must not be preceded by a word character, so URL schemes (https://) never match.
        ("private-local-drive", re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:/(?!/)")),
        ("private-local-drive", re.compile(r"(?<![A-Za-z0-9_])/mnt/[a-z]/[A-Za-z0-9_.~-]")),
        # A local file URI that actually names a path (the bare scheme in prose is fine).
        ("local-file-uri", re.compile(r"\bfile:///?[A-Za-z0-9_~.%-]", re.I)),
        ("private-portal-or-repo", re.compile(
            r"(?:" + "lean\\." + "rascommander\\." + "info"
            + r"|" + "AGI" + ":" + "AGI"
            + r"|" + "CLB-" + "Repos"
            + r")",
            re.I,
        )),
        ("private-account", re.compile(
            r"\b(?:" + "claude-" + "ajith"
            + r"|" + "claude-" + "mallory"
            + r"|" + "claude" + "Agent"
            + r"|" + "antigravity-" + "bill-ultra"
            + r"|" + c + "git"
            + r"|" + "ras-commander-" + "lean-private"
            + r")\b"
        )),
    )


def _build_public_terminology_rules():
    return (
        ("retired-term-cert", re.compile(r"\b" + "cert" + "ified" + r"\b", re.I)),
        ("retired-term-reg", re.compile(r"\b" + "regulatory" + r"\s+" + "solvers" + r"\b", re.I)),
    )


def _build_public_terminology_allowlist():
    # Narrow allow-list for proper conference names (e.g. ACM SIGPLAN CPP).
    return (
        re.compile(r"\b" + "Cert" + "ified" + r"\s+Programs\s+and\s+Proofs\b", re.I),
    )


INFRA_RULES = _build_rules()

# ORCID iDs carry an ISO 7064 MOD 11-2 check character; an invalid one is a retired or mistyped iD.
ORCID_RE = re.compile(r"(?<![0-9A-Za-z-])(\d{4})-(\d{4})-(\d{4})-(\d{3}[\dX])(?![0-9A-Za-z-])")


def orcid_checksum_ok(orcid):
    """True iff the 16-character ORCID iD (with or without hyphens) has a valid check character."""
    digits = orcid.replace("-", "").upper()
    if len(digits) != 16 or not digits[:15].isdigit() or not (digits[15].isdigit() or digits[15] == "X"):
        return False
    total = 0
    for ch in digits[:15]:
        total = (total + int(ch)) * 2
    check = (12 - total % 11) % 11
    return digits[15] == ("X" if check == 10 else str(check))
PUBLIC_TERM_RULES = _build_public_terminology_rules()
PUBLIC_TERM_ALLOWLIST = _build_public_terminology_allowlist()


def scan_repo(root):
    hits = []
    for folder, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for name in sorted(files):
            if name in SKIP_FILES:
                continue
            full = os.path.join(folder, name)
            rel = os.path.relpath(full, root).replace(os.sep, "/")
            try:
                with open(full, "rb") as fh:
                    raw = fh.read()
            except OSError:
                continue
            if b"\x00" in raw[:4096]:
                continue
            text = raw.decode("utf-8", "replace")
            for secret_name in scan_secrets(text):
                hits.append((rel, 0, "secret:" + secret_name))
            for lineno, line in enumerate(text.splitlines(), 1):
                labels = []
                for label, rx in INFRA_RULES:
                    if label not in labels and rx.search(line):
                        labels.append(label)
                if any(not orcid_checksum_ok("".join(m.groups())) for m in ORCID_RE.finditer(line)):
                    labels.append("invalid-orcid-checksum")
                hits.extend((rel, lineno, label) for label in labels)
                if rel.endswith(PUBLIC_DOC_SUFFIXES) and not rel.startswith("tests/"):
                    scrubbed = line
                    for allow_rx in PUBLIC_TERM_ALLOWLIST:
                        scrubbed = allow_rx.sub("", scrubbed)
                    for label, rx in PUBLIC_TERM_RULES:
                        if rx.search(scrubbed):
                            hits.append((rel, lineno, label))
    return hits


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--root", default=DEFAULT_ROOT)
    args = parser.parse_args(argv)
    hits = scan_repo(args.root)
    for rel, lineno, label in hits:
        loc = "%s:%d" % (rel, lineno) if lineno else rel
        print("LEAK  %s  [%s]" % (loc, label), file=sys.stderr)
    print("%s: leak scan completed with %d hit(s)" % ("FAIL" if hits else "OK", len(hits)))
    return 1 if hits else 0


if __name__ == "__main__":
    sys.exit(main())
