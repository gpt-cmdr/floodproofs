#!/usr/bin/env python3
"""Validate CLAIM_MAP.md line references, heading anchors, scope table, plain-language summary, and retired-term hygiene.

Usage:
  python scripts/check_claim_map.py papers/<slug>
  python scripts/check_claim_map.py papers/<slug>/CLAIM_MAP.md [--manuscript papers/<slug>/manuscript.md]

Standard library only. Zero internal path dependencies.
"""

from __future__ import annotations

import argparse
import os
import re
import sys

HEADING_RE = re.compile(r"^\s{0,3}#{1,6}\s+(.+?)\s*#*\s*$")
# Mandatory scope-table heading. Proof-system neutral (docs/PROOF_SYSTEMS.md): accepts
# "What the Proof(s) Does/Do NOT Prove", the legacy "What Lean Does NOT Prove", and a named
# system such as "What Isabelle/HOL Does NOT Prove".
NON_PROVE_HEADING_RE = re.compile(
    r"\bwhat\s+(?:the\s+proofs?|[A-Za-z0-9][\w./+\-]*(?:\s+[\w./+\-]+){0,3}?)\s+(?:does|do)\s+not\s+prove\b",
    re.I,
)
RUNG_CONTEXT_RE = re.compile(r"(?:claim\s+(?:level|ladder)|rung)", re.I)

# Constructed from fragments so this script never embeds retired tokens verbatim.
RETIRED_RULES = (
    ("retired-endorsement-term", re.compile(r"\b" + "cert" + "ified" + r"\b", re.I)),
    ("retired-regulatory-phrase", re.compile(r"\b" + "regulatory" + r"\s+" + "solvers" + r"\b", re.I)),
)

# Narrow allow-list for proper conference names (e.g. ACM SIGPLAN CPP).
RETIRED_ALLOWLIST = (
    re.compile(r"\b" + "Cert" + "ified" + r"\s+Programs\s+and\s+Proofs\b", re.I),
)


def _build_line_ref_re(manuscript_basename: str) -> re.Pattern[str]:
    names = ["manuscript.md"]
    if manuscript_basename and manuscript_basename not in names:
        names.append(manuscript_basename)
    file_alt = "|".join(re.escape(n) for n in names)
    # Ranges accept an ASCII hyphen or a Unicode en-dash (U+2013), e.g. L183-L191 or L183\u2013L191.
    dash = r"[-\u2013]"
    return re.compile(
        r"(?:(?:\b(?:" + file_alt + r"):)|(?:#))L(\d+)(?:\s*" + dash + r"\s*L?(\d+))?\b"
        r"|\bL(\d+)\s*" + dash + r"\s*L(\d+)\b"
    )


def _build_anchor_link_re(manuscript_basename: str) -> re.Pattern[str]:
    names = ["manuscript.md"]
    if manuscript_basename and manuscript_basename not in names:
        names.append(manuscript_basename)
    file_alt = "|".join(re.escape(n) for n in names)
    return re.compile(
        r"(?:\]\((?:(?:" + file_alt + r"))?#([a-z0-9][a-z0-9_-]*)\))"
        r"|(?:\b(?:" + file_alt + r")#([a-z0-9][a-z0-9_-]*))"
    )


def heading_to_slug(text: str) -> str:
    """GitHub-exact (GFM) Markdown heading slug.

    Lowercase, strip inline Markdown formatting and punctuation other than
    hyphens/underscores/spaces, and replace each space individually with '-'
    without collapsing consecutive hyphens (so 'A — B' and 'A / B' yield 'a--b').
    """
    cleaned = re.sub(r"`([^`]*)`", r"\1", text)
    cleaned = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", cleaned)
    cleaned = cleaned.strip().lower()
    cleaned = re.sub(r"[^a-z0-9 _-]", "", cleaned)
    return cleaned.replace(" ", "-")


def _iter_non_code_lines(manuscript_text: str):
    """Yield lines outside Markdown fenced code blocks (``` or ~~~) and HTML comments."""
    scrubbed = re.sub(r"<!--.*?-->", lambda m: "\n" * m.group(0).count("\n"), manuscript_text, flags=re.S)
    fence_char = None
    fence_len = 0
    for line in scrubbed.splitlines():
        s = line.lstrip()
        if fence_char is None:
            fm = re.match(r"^(`{3,}|~{3,})", s)
            if fm:
                fence_char = fm.group(1)[0]
                fence_len = len(fm.group(1))
                continue
            yield line
        else:
            if re.match(r"^" + re.escape(fence_char) + r"{" + str(fence_len) + r",}\s*$", s):
                fence_char = None
                fence_len = 0


def extract_anchors(manuscript_text: str) -> set[str]:
    anchors = set()
    counts: dict[str, int] = {}
    for line in _iter_non_code_lines(manuscript_text):
        match = HEADING_RE.match(line)
        if not match:
            continue
        base = heading_to_slug(match.group(1))
        if not base:
            continue
        idx = counts.get(base, 0)
        counts[base] = idx + 1
        anchors.add(base if idx == 0 else "%s-%d" % (base, idx))
    return anchors


def check_claim_map(claim_map_path: str, manuscript_path: str) -> list[str]:
    """Return list of human-readable error strings (empty list means PASS)."""
    errors: list[str] = []
    if not os.path.isfile(claim_map_path):
        return ["missing CLAIM_MAP file: %s" % claim_map_path]
    if not os.path.isfile(manuscript_path):
        return ["missing manuscript file: %s" % manuscript_path]

    with open(claim_map_path, "r", encoding="utf-8", errors="replace") as fh:
        claim_text = fh.read()
    with open(manuscript_path, "r", encoding="utf-8", errors="replace") as fh:
        manuscript_text = fh.read()

    ms_lines = manuscript_text.splitlines()
    total_lines = len(ms_lines)
    anchors = extract_anchors(manuscript_text)

    if total_lines == 0:
        errors.append("manuscript is empty: %s" % manuscript_path)

    # Check mandatory "What Lean Does NOT Prove" and "Plain-Language Executive Summary"
    # Markdown headings outside code fences & HTML comments.
    # Rules enforced for Plain-Language Executive Summary:
    #   1. Complete heading match (optional "Executive", no stray surrounding text).
    #   2. Must appear immediately before "## Abstract" whenever an Abstract heading exists.
    #   3. Word count must fall within the required 250-400 word window.
    has_non_prove_heading = False
    has_plain_lang_heading = False
    plain_lang_heading_count = 0
    plain_lang_heading_idx: int | None = None
    abstract_heading_idx: int | None = None
    heading_idx = 0
    in_plain_lang_section = False
    plain_lang_lines: list[str] = []
    for line in _iter_non_code_lines(manuscript_text):
        hm = HEADING_RE.match(line)
        if hm:
            heading_text = hm.group(1).strip()
            if in_plain_lang_section:
                in_plain_lang_section = False
            if NON_PROVE_HEADING_RE.search(heading_text):
                has_non_prove_heading = True
            if re.fullmatch(r"plain[- ]language\s+(?:executive\s+)?summary", heading_text, re.I):
                has_plain_lang_heading = True
                plain_lang_heading_count += 1
                if plain_lang_heading_idx is None:
                    plain_lang_heading_idx = heading_idx
                    in_plain_lang_section = True
            elif re.fullmatch(r"abstract", heading_text, re.I) and abstract_heading_idx is None:
                abstract_heading_idx = heading_idx
            heading_idx += 1
            continue
        if in_plain_lang_section:
            stripped = line.strip()
            if stripped and not re.fullmatch(r"[-*_]{3,}", stripped):
                plain_lang_lines.append(stripped)
    if not has_non_prove_heading:
        errors.append(
            "manuscript missing mandatory 'What the Proof Does NOT Prove' (or legacy 'What Lean Does NOT Prove') heading: %s"
            % manuscript_path
        )
    if not has_plain_lang_heading:
        errors.append(
            "manuscript missing mandatory 'Plain-Language Executive Summary' heading: %s" % manuscript_path
        )
    else:
        if plain_lang_heading_count > 1:
            errors.append(
                "manuscript has duplicate 'Plain-Language Executive Summary' headings (%d): %s"
                % (plain_lang_heading_count, manuscript_path)
            )
        plain_lang_words = len(re.findall(r"[A-Za-z0-9]+(?:[-'\u2019][A-Za-z0-9]+)*", "\n".join(plain_lang_lines)))
        if plain_lang_words == 0:
            errors.append(
                "manuscript 'Plain-Language Executive Summary' section is empty: %s" % manuscript_path
            )
        elif not (250 <= plain_lang_words <= 400):
            errors.append(
                "manuscript 'Plain-Language Executive Summary' word count (%d) outside required 250-400 word range: %s"
                % (plain_lang_words, manuscript_path)
            )
        if abstract_heading_idx is not None and plain_lang_heading_idx != abstract_heading_idx - 1:
            errors.append(
                "manuscript 'Plain-Language Executive Summary' must appear immediately before 'Abstract': %s"
                % manuscript_path
            )

    # Check retired status words in both files (with narrow proper-name allow-list)
    for label_file, content in ((claim_map_path, claim_text), (manuscript_path, manuscript_text)):
        for lineno, line in enumerate(content.splitlines(), 1):
            scrubbed = line
            for allow_rx in RETIRED_ALLOWLIST:
                scrubbed = allow_rx.sub("", scrubbed)
            for rule_name, rx in RETIRED_RULES:
                if rx.search(scrubbed):
                    errors.append("%s:%d: forbidden retired terminology (%s)" % (label_file, lineno, rule_name))

    # Validate every line reference and heading anchor in CLAIM_MAP.md
    ms_basename = os.path.basename(manuscript_path)
    line_ref_re = _build_line_ref_re(ms_basename)
    anchor_link_re = _build_anchor_link_re(ms_basename)

    refs_checked = 0
    for lineno, line in enumerate(claim_text.splitlines(), 1):
        for match in line_ref_re.finditer(line):
            if match.group(1) is not None:
                start = int(match.group(1))
                end = int(match.group(2)) if match.group(2) else start
            else:
                # Ignore L1-L4 when explicitly describing the claim ladder / rungs
                if match.group(3) == "1" and match.group(4) == "4":
                    ctx = line[max(0, match.start() - 35):match.end() + 20]
                    if RUNG_CONTEXT_RE.search(ctx):
                        continue
                start = int(match.group(3))
                end = int(match.group(4))
            refs_checked += 1
            if start < 1 or end < 1:
                errors.append("%s:%d: invalid line reference %s (must be >= 1)" % (
                    claim_map_path, lineno, match.group(0)))
            elif start > end:
                errors.append("%s:%d: reversed line range %s" % (
                    claim_map_path, lineno, match.group(0)))
            elif end > total_lines:
                errors.append("%s:%d: line reference %s exceeds manuscript length (%d lines)" % (
                    claim_map_path, lineno, match.group(0), total_lines))

        # Check explicit Markdown anchor links and manuscript.md#slug references
        for match in anchor_link_re.finditer(line):
            slug = match.group(1) or match.group(2)
            refs_checked += 1
            if slug not in anchors:
                errors.append("%s:%d: anchor #%s not found in %s" % (
                    claim_map_path, lineno, slug, ms_basename))

    if refs_checked == 0:
        errors.append("%s: no manuscript references found (expected L<a>-L<b>, manuscript.md:L<n>, #L<n>, or [link](#anchor))" % claim_map_path)

    return errors


def resolve_paths(target: str, manuscript_override: str | None = None) -> tuple[str, str]:
    if os.path.isdir(target):
        claim_map = os.path.join(target, "CLAIM_MAP.md")
        manuscript = manuscript_override or os.path.join(target, "manuscript.md")
    else:
        claim_map = target
        manuscript = manuscript_override or os.path.join(os.path.dirname(os.path.abspath(target)), "manuscript.md")
    return claim_map, manuscript


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("target", help="paper directory containing CLAIM_MAP.md + manuscript.md, or path to CLAIM_MAP.md")
    parser.add_argument("--manuscript", help="explicit path to manuscript.md")
    args = parser.parse_args(argv)

    claim_map, manuscript = resolve_paths(args.target, args.manuscript)
    errors = check_claim_map(claim_map, manuscript)
    for err in errors:
        print("ERROR %s" % err, file=sys.stderr)
    if errors:
        print("FAIL: claim map check failed with %d error(s)" % len(errors))
        return 1
    print("OK: claim map verified (%s -> %s)" % (claim_map, manuscript))
    return 0


if __name__ == "__main__":
    sys.exit(main())
