#!/usr/bin/env python3
"""Offline verification of ./dist for floodproofs.com. Standard library only.

Run:  PYTHONDONTWRITEBYTECODE=1 python -I -B verify_site.py
Checks: internal links and #anchors, required files, strict-CSP compatibility (no inline script/style,
no event handlers, no style attributes, no third-party origins for assets), forbidden private/held
strings across every file, bytecode artifacts, tag balance, duplicate ids, the locked masthead/nav/tagline,
the Paper Hub (counters, chips, entries vs feed), the ledger and T13 disclosures, llms.txt and
feeds/hub.json. Exit code 0 iff everything passes.
"""

from __future__ import annotations

import json
import os
import re
import struct
import sys
import xml.etree.ElementTree as ET
import xml.parsers.expat as expat
import zlib
from html.parser import HTMLParser
from urllib.parse import unquote, urlparse

ROOT = os.path.dirname(os.path.abspath(__file__))
DIST = os.path.join(ROOT, "dist")

REQUIRED = ["index.html", "preprints.html", "articles.html", "proofs.html", "ledger.html", "factory.html", "collab.html",
            "submit.html", "screening.html", "agents.html",
            "papers/floodproofs-flagship.html", "papers/floodproofs-flagship.bib", "papers/floodproofs-flagship.md",
            "404.html", "style.css", "site.js", "favicon.svg", "logo.svg", "logo-light.svg", "logo-dark.svg",
            "logo.png", "logo-light.png", "logo-dark.png", "logo-mark-day.png", "logo-mark-night.png",
            "logo-card-day.png", "logo-card-night.png", "robots.txt", "_headers", "_redirects",
            "sitemap.xml", "llms.txt", "proofs.json", "factory.json", "feeds/hub.json", "feeds/articles.xml"]

SITE = "https://floodproofs.com"
SITE_HOST = urlparse(SITE).netloc
SITE_NAME = "FloodProofs"
WORDMARK = "Flood<span>Proofs</span>"
AUTHOR = "William M. Katzenmeyer, P.E., C.F.M."
LLM_FORWARD = "https://clbengineering.com/llm-forward"
ORCID_URL = "https://orcid.org/0009-0009-3288-8204"
GH = "https://github.com/gpt-cmdr/floodproofs"

TAGLINE = "Lean into the LLM Forward Future of Flood Science with Formal Verifications"
HERO_HEADLINE = "Machine-validated mathematical exploration in pursuit of better flood science."
THESIS_HEADING = "Core thesis: machine-validated mathematical exploration in pursuit of better flood science"
NAV_EXPECTED = [("index.html", "Home"), ("preprints.html", "Preprints"), ("articles.html", "Articles"),
                ("factory.html", "Knowledge Factory"), ("submit.html", "Submit")]
SUBMIT_EMAIL = "submit@floodproofs.com"
CHIPS_EXPECTED = ["all", "pack", "refutation", "method", "controls"]
UPSTREAM = "OpenSWMM Engine, developed by HydroCouple"

# Post-merge main facts (gpt-cmdr/floodproofs PR #7 merged at d89c7c0) and the Chord-Newton ground truth
# (faer Sprint 1 benchmark report, section 4): 0.73-1.07x over every measured configuration, 0.74-0.97x at rho_max 0.35.
B1D2D_RUN_ID = "48589921937"
FAER_RUN_ID = "48594415568"
FAER_MERGE_SHA = "d89c7c09fd48f675785abab6fcacd8de1f622185"
FAER_MERGE = FAER_MERGE_SHA[:7]
EP45_RUN_ID = "48704074437"
EP45_COMMIT_SHA = "e6e41b53b05be1945ed25878cca10b8f6c58c17c"
SUBGRID_RUN_ID = "48991902645"
SUBGRID_COMMIT_SHA = "923f795fa440f1fc29e1cd2c95107d07176216fc"
SUBGRID_ATTEST_ID = "80293610"
TIER_A_THEOREMS = 226
# Pack, frozen statements, Tier A run on main, certificate SHA-256 (since 2026-12-26).
TIER_A_BATCH = [
    ("fenchel_zero_solve_cert", 17, "52026679699", "2d4288ca6cf685350b08e590b77474d49f1b8002ad38ca8cf31fc16bfff80192"),
    ("subgrid_fwave_conservation", 6, "52027801778", "7eb0e2b8067ebc479d60227416e93e022440e5273506f557ee08381a3f1484b8"),
    ("prox_cheb_kron_conservation", 6, "52028668353", "b084512140a7383a41a911949327cf7e0f21b050e1ccf7e31e71bde7abba7e8b"),
    ("subgrid_tilted_weir_impossibility", 5, "52029432968", "bd06a7580a16934ba9d2f0d1fba76d8e12d1a514222dcb0a6871c0c569e3a44f"),
    ("lts_drd_conservation", 6, "52030175753", "5efc16bbbcb1faf971b5a9d55712883f92278d6cdbf2c0a185ddd3a759389711"),
    ("kron_lts_nepin_guarantees", 6, "52033658614", "51398b3e9542d262e1e7975989550e5b39304b09454ba929fb43ae8f36f0f31c"),
    ("cheb_eft_delestre_barriers", 5, "52034649477", "692d973bd36aa41401d38b62d7f554ce82eb794e397fb3e9e30954a52d8b420f"),
    ("mass_conservation_krylov", 15, "52305002496", "e5f6175d559a221a8f29a46cd83976e0bf62babf3f337870ab595f707635544b"),
]
CHORD_ALL_U, CHORD_DEF_U = "0.73–1.07×", "0.74–0.97×"
CHORD_ALL_H, CHORD_DEF_H = "0.73&ndash;1.07&times;", "0.74&ndash;0.97&times;"

# Fragments are joined so this file never embeds a forbidden token verbatim in one piece.
FORBIDDEN = {
    "retired hostname": "lean." + "rascommander.info",
    "old canonical URL": "://flood" + "lean.com",
    "old brand domain": "flood" + "lean.com",
    "old formerly brand": "formerly " + "FloodLean",
    "old repo URL": "gpt-cmdr/flood" + "lean",
    "old flagship slug": "flood" + "lean-flagship",
    "old brand prose": "Flood" + "Lean ",
    "old brand colon": "Flood" + "Lean:",
    "old brand period": "Flood" + "Lean.",
    "old brand possessive": "Flood" + "Lean's",
    "retired ORCID": "0009-0003-" + "2907-1906",
    "drive G": "G:" + "\\",
    "drive H": "H:" + "\\",
    "drive C": "C:" + "\\",
    "drive G fwd": "G:" + "/",
    "drive H fwd": "H:" + "/",
    "drive C fwd": "C:" + "/",
    "retired term hyphen": "cert-" + "ified",
    "retired term regulatory": "regulatory " + "solvers",
    "retired slogan": "on the " + "wheel",
    "stale PR branch": "docs/floodlean-v22-" + "frontier-methodology",
    "stale awaiting-merge": "awaiting human maintainer " + "merge",
}

# Names that must not appear on the site but should not be listed in a public repository either. Kept outside it:
#   FLOODLEAN_PRIVATE_DENYLIST=<path to a JSON object {label: text}>. Force loading it with --require-private.
PRIVATE_DENYLIST = os.environ.get("FLOODLEAN_PRIVATE_DENYLIST", "")

RETIRED_CERT_RE = re.compile(r"\b" + "certi" + r"fied\b", re.I)
RETIRED_CERT_ALLOW = re.compile(
    r"\b" + "Certi" + r"fied\s+Programs\s+and\s+Proofs\b"
    r"|\bRigorously\s+" + "Certi" + r"fied\s+Neural-Network\s+Computation\s+of\s+Nonlinear\s+Water\s+Waves\s+at\s+Near-Machine\s+Precision\b",
    re.I,
)
OVERFLOW_CHECKS_U = "0.91–1.26×"


class Scan(HTMLParser):
    VOID = {"meta", "link", "br", "hr", "img", "input", "source", "wbr", "col", "area", "base"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.ids, self.hrefs, self.srcs, self.ext_assets = [], [], [], []
        self.problems, self.stack = [], []
        self.inline_script = self.inline_style = False
        self.nav_links = []
        self.in_nav = False
        self.articles = []          # (id, data-cat)
        self.chip_btns = []         # data-cat values
        self.stats = []
        self.classes = set()
        self.svg_titles = 0

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag not in self.VOID:
            self.stack.append(tag)
        if "id" in a:
            self.ids.append(a["id"])
        if "class" in a:
            self.classes.update((a["class"] or "").split())
        if tag == "a" and "href" in a:
            self.hrefs.append(a["href"])
        if tag == "link" and "href" in a:
            self.hrefs.append(a["href"])
            if (a.get("rel") or "") in ("stylesheet", "icon", "preload", "prefetch", "modulepreload", "manifest") \
                    and (a["href"] or "").startswith(("http://", "https://", "//")):
                self.ext_assets.append(a["href"])
        if tag in ("script", "img") and a.get("src"):
            self.srcs.append(a["src"])
            if a["src"].startswith(("http://", "https://", "//")):
                self.ext_assets.append(a["src"])
        if tag == "script" and not a.get("src"):
            self.inline_script = True
        if tag == "style":
            self.inline_style = True
        for k in a:
            if k.startswith("on"):
                self.problems.append("inline event handler %s on <%s>" % (k, tag))
        if "style" in a:
            self.problems.append("inline style attribute on <%s>" % tag)
        if tag == "a" and (a.get("href") or "").lower().startswith("javascript:"):
            self.problems.append("javascript: URL")
        if tag == "nav" and a.get("aria-label") == "Primary":
            self.in_nav = True
        if tag == "a" and self.in_nav:
            self.nav_links.append((a.get("href"), a.get("aria-current")))
            self._cur = len(self.nav_links) - 1
        if tag == "article" and "paper-row" in (a.get("class") or "").split():
            self.articles.append((a.get("id"), a.get("data-cat")))
        if tag == "button" and "chip-btn" in (a.get("class") or "").split():
            self.chip_btns.append(a.get("data-cat"))
        if tag == "a" and "stat" in (a.get("class") or "").split():
            self.stats.append(a.get("data-filter"))

    def handle_endtag(self, tag):
        if tag in self.VOID:
            return
        if tag == "nav":
            self.in_nav = False
        if not self.stack or self.stack[-1] != tag:
            self.problems.append("unbalanced </%s> (open: %s)" % (tag, self.stack[-3:]))
            if tag in self.stack:
                while self.stack and self.stack.pop() != tag:
                    pass
        else:
            self.stack.pop()


def _decode_pdf_literal(data: bytes, start: int) -> tuple[bytes, int]:
    out = bytearray()
    depth = 1
    i = start + 1
    n = len(data)
    simple = {ord("n"): 10, ord("r"): 13, ord("t"): 9, ord("b"): 8, ord("f"): 12}
    while i < n and depth > 0:
        b = data[i]
        if b == 92:
            i += 1
            if i >= n:
                break
            nb = data[i]
            if nb == 13:
                i += 2 if (i + 1 < n and data[i + 1] == 10) else 1
            elif nb == 10:
                i += 1
            elif 48 <= nb <= 55:
                end = min(i + 3, n)
                j = i
                while j < end and 48 <= data[j] <= 55:
                    j += 1
                out.append(int(data[i:j], 8) & 0xFF)
                i = j
            elif nb in simple:
                out.append(simple[nb])
                i += 1
            else:
                out.append(nb)
                i += 1
        elif b == 40:
            depth += 1
            out.append(b)
            i += 1
        elif b == 41:
            depth -= 1
            if depth > 0:
                out.append(b)
            i += 1
        else:
            out.append(b)
            i += 1
    return bytes(out), i


_PDF_WS = frozenset((0, 9, 10, 12, 13, 32))
_PDF_DELIMS = frozenset(b"()<>[]{}/%") | _PDF_WS
_PDF_EOL_RE = re.compile(rb"[\r\n]")
_PDF_ENDSTREAM_RE = re.compile(rb"(?:\r\n|\r|\n)?endstream")
_PDF_SCAN_TOK_RE = re.compile(
    rb"(?:%[^\r\n]*|[\x00\t\n\x0c\r ]+)|([^\x00\t\n\x0c\r ()<>[\]{}/%]+|[()<>[\]{}/])"
)


def _skip_pdf_ws_comments(data: bytes, pos: int) -> int:
    n = len(data)
    while pos < n:
        b = data[pos]
        if b in _PDF_WS:
            pos += 1
        elif b == 37:
            m = _PDF_EOL_RE.search(data, pos + 1)
            pos = m.end() if m else n
        else:
            break
    return pos


def _decode_pdf_hex(data: bytes, start: int) -> tuple[bytes, int]:
    end = data.find(b">", start + 1)
    if end == -1:
        return b"", len(data)
    hex_digits = re.sub(rb"[\x00\t\n\x0c\r ]+", b"", data[start + 1:end])
    if len(hex_digits) % 2 == 1:
        hex_digits += b"0"
    try:
        return bytes.fromhex(hex_digits.decode("ascii")), end + 1
    except ValueError:
        return b"", end + 1


def _decode_pdf_string_at(data: bytes, pos: int) -> tuple[bytes | None, int]:
    pos = _skip_pdf_ws_comments(data, pos)
    if pos >= len(data):
        return None, pos
    ch = data[pos]
    if ch == 40:
        return _decode_pdf_literal(data, pos)
    if ch == 60 and (pos + 1 >= len(data) or data[pos + 1] != 60):
        return _decode_pdf_hex(data, pos)
    return None, pos


def _pdf_string_is_file_uri(decoded: bytes) -> bool:
    if decoded.startswith(b"\xfe\xff"):
        try:
            text = decoded[2:].decode("utf-16-be", errors="ignore").encode("utf-8")
        except UnicodeError:
            text = decoded
    else:
        text = decoded
    return re.match(rb"^[\x00\t\n\x0c\r ]*file\s*:", text, re.I) is not None


def _safe_pdf_int(tok: bytes) -> int | None:
    if not tok or len(tok) > 32:
        return None
    if tok[0] in (43, 45):
        if len(tok) == 1 or not tok[1:].isdigit():
            return None
    elif not tok.isdigit():
        return None
    return int(tok)


def _parse_pdf_name(data: bytes, start: int) -> tuple[bytes, int]:
    out = bytearray()
    i = start + 1
    n = len(data)
    while i < n and data[i] not in _PDF_DELIMS:
        if data[i] == 35 and i + 2 < n:
            try:
                out.append(int(data[i + 1:i + 3].decode("ascii"), 16))
                i += 3
                continue
            except ValueError:
                pass
        out.append(data[i])
        i += 1
    return bytes(out), i


def _parse_pdf_value(data: bytes, pos: int, depth: int = 0) -> tuple[tuple[str, object] | None, int]:
    if depth > 40:
        return None, len(data)
    pos = _skip_pdf_ws_comments(data, pos)
    n = len(data)
    if pos >= n:
        return None, pos
    ch = data[pos]
    if ch == 40:
        val, nxt = _decode_pdf_literal(data, pos)
        return ("str", val), nxt
    if ch == 60:
        if pos + 1 < n and data[pos + 1] == 60:
            i = pos + 2
            entries: dict[bytes, tuple[str, object]] = {}
            while i < n:
                i = _skip_pdf_ws_comments(data, i)
                if i + 1 < n and data[i] == 62 and data[i + 1] == 62:
                    return ("dict", entries), i + 2
                if i >= n or data[i] != 47:
                    if i >= n:
                        break
                    _, nxt = _parse_pdf_value(data, i, depth + 1)
                    if nxt <= i:
                        break
                    i = nxt
                    continue
                key, i = _parse_pdf_name(data, i)
                val, i = _parse_pdf_value(data, i, depth + 1)
                if val is not None:
                    entries[key] = val
            return ("dict", entries), i
        val, nxt = _decode_pdf_hex(data, pos)
        return ("str", val), nxt
    if ch == 91:
        i = pos + 1
        items: list[tuple[str, object]] = []
        while i < n:
            i = _skip_pdf_ws_comments(data, i)
            if i < n and data[i] == 93:
                return ("array", items), i + 1
            val, nxt = _parse_pdf_value(data, i, depth + 1)
            if val is None or nxt <= i:
                break
            items.append(val)
            i = nxt
        return ("array", items), i
    if ch == 47:
        name, nxt = _parse_pdf_name(data, pos)
        return ("name", name), nxt
    if ch in (41, 62, 93):
        return None, pos + 1
    end = pos
    while end < n and data[end] not in _PDF_DELIMS:
        end += 1
    tok = data[pos:end]
    num = _safe_pdf_int(tok)
    if num is not None:
        if num >= 0:
            p2 = _skip_pdf_ws_comments(data, end)
            e2 = p2
            while e2 < n and data[e2] not in _PDF_DELIMS:
                e2 += 1
            tok2 = data[p2:e2]
            gen = _safe_pdf_int(tok2)
            if gen is not None and gen >= 0 and tok2.isdigit():
                p3 = _skip_pdf_ws_comments(data, e2)
                if p3 < n and data[p3] == 82 and (p3 + 1 >= n or data[p3 + 1] in _PDF_DELIMS):
                    return ("ref", (num, gen)), p3 + 1
        return ("int", num), end
    return ("kw", tok), end


def _parse_pdf_obj_header_at(data: bytes, pos: int) -> tuple[tuple[int, int], int] | None:
    n = len(data)
    if pos >= n or not (48 <= data[pos] <= 57):
        return None
    end1 = pos
    while end1 < n and 48 <= data[end1] <= 57 and end1 - pos <= 33:
        end1 += 1
    if end1 >= n or end1 - pos > 32 or data[end1] not in _PDF_DELIMS:
        return None
    p2 = _skip_pdf_ws_comments(data, end1)
    if p2 >= n or not (48 <= data[p2] <= 57):
        return None
    end2 = p2
    while end2 < n and 48 <= data[end2] <= 57 and end2 - p2 <= 33:
        end2 += 1
    if end2 >= n or end2 - p2 > 32 or data[end2] not in _PDF_DELIMS:
        return None
    p3 = _skip_pdf_ws_comments(data, end2)
    if data[p3:p3 + 3] == b"obj" and (p3 + 3 >= n or data[p3 + 3] in _PDF_DELIMS):
        num = _safe_pdf_int(data[pos:end1])
        gen = _safe_pdf_int(data[p2:end2])
        if num is not None and gen is not None:
            return (num, gen), p3 + 3
    return None


def _parse_pdf_xref_offsets(raw_pdf: bytes) -> dict[tuple[int, int], int]:
    offsets: dict[tuple[int, int], int] = {}
    xref_entry_re = re.compile(rb"(\d{10}) (\d{5}) ([nf])")
    n = len(raw_pdf)
    for m in re.finditer(rb"(?:^|[\r\n])xref[\t ]*(?:\r\n|\r|\n)", raw_pdf):
        p = m.end()
        while p < n:
            p = _skip_pdf_ws_comments(raw_pdf, p)
            if raw_pdf[p:p + 7] == b"trailer":
                break
            hdr = re.match(rb"(\d+)[\t ]+(\d+)[\t ]*(?:\r\n|\r|\n)", raw_pdf[p:p + 64])
            if not hdr:
                break
            first_num = _safe_pdf_int(hdr.group(1))
            count = _safe_pdf_int(hdr.group(2))
            if first_num is None or count is None or count < 0:
                break
            p += hdr.end()
            max_entries = min(count, max(0, (n - p) // 18) + 1)
            for idx in range(max_entries):
                em = xref_entry_re.match(raw_pdf, p)
                if not em:
                    break
                if em.group(3) == b"n":
                    offsets[(first_num + idx, int(em.group(2)))] = int(em.group(1))
                p = em.end()
                while p < n and raw_pdf[p] in (9, 10, 13, 32):
                    p += 1
    return offsets


def _scan_indirect_int_objects(raw_pdf: bytes) -> dict[tuple[int, int], list[tuple[int, int]]]:
    found: dict[tuple[int, int], list[tuple[int, int]]] = {}
    t0 = t1 = t2 = t3 = t4 = (0, b"")
    for m in _PDF_SCAN_TOK_RE.finditer(raw_pdf):
        tok = m.group(1)
        if tok is None:
            continue
        t0, t1, t2, t3, t4 = t1, t2, t3, t4, (m.start(1), tok)
        if tok == b"endobj" and t2[1] == b"obj":
            num_tok, gen_tok, val_tok = t0[1], t1[1], t3[1]
            if num_tok.isdigit() and gen_tok.isdigit():
                num_i = _safe_pdf_int(num_tok)
                gen_i = _safe_pdf_int(gen_tok)
                val_i = _safe_pdf_int(val_tok)
                if num_i is not None and gen_i is not None and val_i is not None:
                    found.setdefault((num_i, gen_i), []).append((t0[0], val_i))
    return found


def _unpredict_png(data: bytes, columns: int, bpp: int = 1) -> bytes:
    row_len = columns * bpp
    stride = row_len + 1
    if row_len <= 0 or len(data) < stride:
        return data
    out = bytearray()
    prev = bytes(row_len)
    pos = 0
    n = len(data)
    while pos + stride <= n:
        flt = data[pos]
        row = bytearray(data[pos + 1:pos + stride])
        pos += stride
        if flt == 1:
            for i in range(bpp, row_len):
                row[i] = (row[i] + row[i - bpp]) & 0xFF
        elif flt == 2:
            for i in range(row_len):
                row[i] = (row[i] + prev[i]) & 0xFF
        elif flt == 3:
            for i in range(row_len):
                left = row[i - bpp] if i >= bpp else 0
                row[i] = (row[i] + ((left + prev[i]) >> 1)) & 0xFF
        elif flt == 4:
            for i in range(row_len):
                a = row[i - bpp] if i >= bpp else 0
                b = prev[i]
                c = prev[i - bpp] if i >= bpp else 0
                p = a + b - c
                pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
                pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                row[i] = (row[i] + pr) & 0xFF
        out.extend(row)
        prev = bytes(row)
    return bytes(out)


def _resolve_pdf_int(val: tuple[str, object] | None, objects: dict[tuple[int, int], tuple[str, object]] | None = None) -> int | None:
    if val is None:
        return None
    kind, inner = val
    if kind == "int" and isinstance(inner, int):
        return inner
    if kind == "ref" and objects and isinstance(inner, tuple):
        target = objects.get(inner)
        if target and target[0] == "int" and isinstance(target[1], int):
            return target[1]
    return None


def _decompress_pdf_stream(chunk: bytes, dct: dict[bytes, tuple[str, object]],
                           objects: dict[tuple[int, int], tuple[str, object]] | None = None) -> bytes | None:
    flt = dct.get(b"Filter")
    if flt is not None and flt[0] == "ref" and objects and isinstance(flt[1], tuple):
        flt = objects.get(flt[1])
    is_flate = False
    if flt is None:
        raw = chunk
    else:
        if flt == ("name", b"FlateDecode"):
            is_flate = True
        elif flt[0] == "array" and flt[1] == [("name", b"FlateDecode")]:
            is_flate = True
        if not is_flate:
            return None
        raw = None
        for wbits in (zlib.MAX_WBITS, -zlib.MAX_WBITS):
            try:
                raw = zlib.decompress(chunk, wbits)
                break
            except zlib.error:
                pass
        if raw is None:
            return None
    dp = dct.get(b"DecodeParms")
    if dp is not None and dp[0] == "ref" and objects and isinstance(dp[1], tuple):
        dp = objects.get(dp[1])
    if dp is not None and dp[0] == "array" and isinstance(dp[1], list) and dp[1]:
        dp = dp[1][0]
        if dp[0] == "ref" and objects and isinstance(dp[1], tuple):
            dp = objects.get(dp[1])
    if dp is not None and dp[0] == "dict" and isinstance(dp[1], dict):
        dp_dct = dp[1]
        pred = _resolve_pdf_int(dp_dct.get(b"Predictor"), objects) or 1
        if pred >= 10:
            cols = _resolve_pdf_int(dp_dct.get(b"Columns"), objects) or 1
            colors = _resolve_pdf_int(dp_dct.get(b"Colors"), objects) or 1
            bpc = _resolve_pdf_int(dp_dct.get(b"BitsPerComponent"), objects) or 8
            bpp = max(1, (colors * bpc + 7) // 8)
            raw = _unpredict_png(raw, cols, bpp)
    return raw


def _extract_objstm_objects(
    dct: dict[bytes, tuple[str, object]],
    payload: bytes,
    objects: dict[tuple[int, int], tuple[str, object]] | None = None,
) -> dict[tuple[int, int], tuple[str, object]]:
    extracted: dict[tuple[int, int], tuple[str, object]] = {}
    decompressed = _decompress_pdf_stream(payload, dct, objects)
    if decompressed is None:
        return extracted
    count = _resolve_pdf_int(dct.get(b"N"), objects)
    first = _resolve_pdf_int(dct.get(b"First"), objects)
    if count is None or first is None or count <= 0 or first < 0 or first > len(decompressed):
        return extracted
    hp = 0
    pairs: list[tuple[int, int]] = []
    for _ in range(min(count, len(decompressed))):
        v_num, hp = _parse_pdf_value(decompressed, hp)
        v_off, hp = _parse_pdf_value(decompressed, hp)
        if v_num and v_num[0] == "int" and v_off and v_off[0] == "int":
            pairs.append((int(v_num[1]), int(v_off[1])))
        else:
            break
    for obj_num, rel_off in pairs:
        if 0 <= first + rel_off < len(decompressed):
            ov, _ = _parse_pdf_value(decompressed, first + rel_off)
            if ov is not None:
                extracted[(obj_num, 0)] = ov
    return extracted


def _parse_pdf_xref_all(raw_pdf: bytes) -> tuple[dict[tuple[int, int], int], dict[tuple[int, int], int]]:
    offsets = _parse_pdf_xref_offsets(raw_pdf)
    compressed: dict[tuple[int, int], int] = {}
    n = len(raw_pdf)
    start_offs: list[int] = []
    seen_starts: set[int] = set()
    scan_pos = 0
    comment_until = -1
    for m in re.finditer(
        rb"(?<![^\x00\t\n\x0c\r ()<>[\]{}/%])(?:startxref|/XRefStm)(?:[\x00\t\n\x0c\r ]|%[^\r\n]*[\r\n])+(\d+)",
        raw_pdf,
    ):
        m_start = m.start()
        if m_start < comment_until:
            continue
        in_comment = False
        while scan_pos < m_start:
            pct = raw_pdf.find(b"%", scan_pos, m_start)
            if pct == -1:
                scan_pos = m_start
                break
            eol = _PDF_EOL_RE.search(raw_pdf, pct + 1)
            if eol is None:
                comment_until = n
                scan_pos = n
                in_comment = True
                break
            scan_pos = eol.end()
            if scan_pos > m_start:
                comment_until = scan_pos
                in_comment = True
                break
        if in_comment:
            continue
        scan_pos = m.end()
        off_val = _safe_pdf_int(m.group(1))
        if off_val is not None and 0 <= off_val < n and off_val not in seen_starts:
            seen_starts.add(off_val)
            start_offs.append(off_val)

    seen_xref_offs: set[int] = set()
    chain_streams: list[tuple[dict[bytes, tuple[str, object]], bytes]] = []
    for sx in start_offs:
        cur_off: int | None = sx
        local_chain: list[tuple[dict[bytes, tuple[str, object]], bytes]] = []
        for _ in range(16):
            if cur_off is None or cur_off < 0 or cur_off >= n or cur_off in seen_xref_offs:
                break
            seen_xref_offs.add(cur_off)
            p = _skip_pdf_ws_comments(raw_pdf, cur_off)
            hdr = _parse_pdf_obj_header_at(raw_pdf, p)
            if hdr is None:
                break
            val, cur = _parse_pdf_value(raw_pdf, hdr[1])
            if val is None or val[0] != "dict" or not isinstance(val[1], dict):
                break
            dct = val[1]
            if dct.get(b"Type") != ("name", b"XRef"):
                break
            cur = _skip_pdf_ws_comments(raw_pdf, cur)
            if not (raw_pdf[cur:cur + 6] == b"stream" and cur + 6 < n and raw_pdf[cur + 6] in (10, 13)):
                break
            s_start = cur + 8 if raw_pdf[cur + 6:cur + 8] == b"\r\n" else cur + 7
            ln_v = dct.get(b"Length")
            if ln_v and ln_v[0] == "int" and isinstance(ln_v[1], int) and ln_v[1] >= 0 and s_start + ln_v[1] <= n:
                payload = raw_pdf[s_start:s_start + ln_v[1]]
            else:
                em = _PDF_ENDSTREAM_RE.search(raw_pdf, s_start)
                if not em:
                    break
                payload = raw_pdf[s_start:em.start()]
            local_chain.append((dct, payload))
            prev_v = dct.get(b"Prev")
            cur_off = prev_v[1] if (prev_v and prev_v[0] == "int" and isinstance(prev_v[1], int)) else None
        chain_streams.extend(reversed(local_chain))

    for dct, payload in chain_streams:
        w_node = dct.get(b"W")
        if not (w_node and w_node[0] == "array" and isinstance(w_node[1], list) and len(w_node[1]) == 3):
            continue
        if not all(x[0] == "int" and isinstance(x[1], int) and x[1] >= 0 for x in w_node[1]):
            continue
        w0, w1, w2 = int(w_node[1][0][1]), int(w_node[1][1][1]), int(w_node[1][2][1])
        rec_len = w0 + w1 + w2
        if rec_len <= 0 or w0 > 8 or w1 > 8 or w2 > 8:
            continue
        raw_stream = _decompress_pdf_stream(payload, dct)
        if raw_stream is None:
            continue
        idx_node = dct.get(b"Index")
        ranges: list[tuple[int, int]] = []
        if idx_node and idx_node[0] == "array" and isinstance(idx_node[1], list) and len(idx_node[1]) >= 2:
            arr = idx_node[1]
            for i in range(0, len(arr) - 1, 2):
                if arr[i][0] == "int" and arr[i + 1][0] == "int":
                    ranges.append((int(arr[i][1]), int(arr[i + 1][1])))
        else:
            sz_node = dct.get(b"Size")
            if sz_node and sz_node[0] == "int" and isinstance(sz_node[1], int):
                ranges.append((0, int(sz_node[1])))
        off_in_stream = 0
        sn = len(raw_stream)
        for first_num, count in ranges:
            max_rows = min(max(0, count), max(0, (sn - off_in_stream) // rec_len))
            for i in range(max_rows):
                rec = raw_stream[off_in_stream:off_in_stream + rec_len]
                off_in_stream += rec_len
                ftype = int.from_bytes(rec[:w0], "big") if w0 > 0 else 1
                f1 = int.from_bytes(rec[w0:w0 + w1], "big") if w1 > 0 else 0
                f2 = int.from_bytes(rec[w0 + w1:rec_len], "big") if w2 > 0 else 0
                obj_num = first_num + i
                if ftype == 1:
                    offsets[(obj_num, f2)] = f1
                    compressed.pop((obj_num, 0), None)
                elif ftype == 2:
                    compressed[(obj_num, 0)] = f1
                    offsets.pop((obj_num, 0), None)
    return offsets, compressed


def _read_top_level_int_at(raw_pdf: bytes, off: int, expected_key: tuple[int, int]) -> int | None:
    n = len(raw_pdf)
    if not (0 <= off < n):
        return None
    hdr = _parse_pdf_obj_header_at(raw_pdf, _skip_pdf_ws_comments(raw_pdf, off))
    if hdr is None or hdr[0] != expected_key:
        return None
    v, p_after = _parse_pdf_value(raw_pdf, hdr[1])
    if v is not None and v[0] == "int" and isinstance(v[1], int):
        p_end = _skip_pdf_ws_comments(raw_pdf, p_after)
        if raw_pdf[p_end:p_end + 6] == b"endobj":
            return v[1]
    return None


def _resolve_stream_length(
    length_val: tuple[str, object] | None,
    s_start: int,
    raw_pdf: bytes,
    objects: dict[tuple[int, int], tuple[str, object]],
    xref_offsets: dict[tuple[int, int], int],
    xref_compressed: dict[tuple[int, int], int],
    objstm_cache: dict[int, dict[tuple[int, int], tuple[str, object]]],
    preloaded_ints: dict[tuple[int, int], int],
    int_fallback_box: list[dict[tuple[int, int], list[tuple[int, int]]] | None],
) -> int | None:
    n = len(raw_pdf)
    if length_val is None:
        return None
    kind, inner = length_val
    if kind == "int" and isinstance(inner, int):
        return inner
    if kind != "ref" or not isinstance(inner, tuple):
        return None
    target = objects.get(inner)
    if target and target[0] == "int" and isinstance(target[1], int):
        return target[1]
    if inner in preloaded_ints:
        cand = preloaded_ints[inner]
        if cand >= 0 and s_start + cand <= n:
            after = _skip_pdf_ws_comments(raw_pdf, s_start + cand)
            if raw_pdf[after:after + 9] == b"endstream":
                return cand
    off = xref_offsets.get(inner)
    if off is not None:
        cand = _read_top_level_int_at(raw_pdf, off, inner)
        if cand is not None and cand >= 0 and s_start + cand <= n:
            after = _skip_pdf_ws_comments(raw_pdf, s_start + cand)
            if raw_pdf[after:after + 9] == b"endstream":
                return cand
    objstm_num = xref_compressed.get(inner)
    if objstm_num is not None:
        if objstm_num not in objstm_cache:
            objstm_cache[objstm_num] = {}
            os_off = xref_offsets.get((objstm_num, 0))
            if os_off is not None and 0 <= os_off < n:
                os_hdr = _parse_pdf_obj_header_at(raw_pdf, _skip_pdf_ws_comments(raw_pdf, os_off))
                if os_hdr is not None and os_hdr[0] == (objstm_num, 0):
                    os_val, os_cur = _parse_pdf_value(raw_pdf, os_hdr[1])
                    os_cur = _skip_pdf_ws_comments(raw_pdf, os_cur)
                    if (
                        os_val is not None
                        and os_val[0] == "dict"
                        and isinstance(os_val[1], dict)
                        and os_val[1].get(b"Type") == ("name", b"ObjStm")
                        and raw_pdf[os_cur:os_cur + 6] == b"stream"
                        and os_cur + 6 < n
                        and raw_pdf[os_cur + 6] in (10, 13)
                    ):
                        os_dct = os_val[1]
                        os_start = os_cur + 8 if raw_pdf[os_cur + 6:os_cur + 8] == b"\r\n" else os_cur + 7
                        os_len = _resolve_pdf_int(os_dct.get(b"Length"), objects)
                        if os_len is None:
                            ln_v = os_dct.get(b"Length")
                            if ln_v and ln_v[0] == "ref" and isinstance(ln_v[1], tuple) and ln_v[1] in xref_offsets:
                                os_len = _read_top_level_int_at(raw_pdf, xref_offsets[ln_v[1]], ln_v[1])
                        if os_len is not None and os_len >= 0 and os_start + os_len <= n:
                            os_payload = raw_pdf[os_start:os_start + os_len]
                        else:
                            os_em = _PDF_ENDSTREAM_RE.search(raw_pdf, os_start)
                            os_payload = raw_pdf[os_start:os_em.start()] if os_em else b""
                        os_aux = dict(objects)
                        for k_name in (b"N", b"First"):
                            kv = os_dct.get(k_name)
                            if kv and kv[0] == "ref" and isinstance(kv[1], tuple) and kv[1] not in os_aux and kv[1] in xref_offsets:
                                iv = _read_top_level_int_at(raw_pdf, xref_offsets[kv[1]], kv[1])
                                if iv is not None:
                                    os_aux[kv[1]] = ("int", iv)
                        objstm_cache[objstm_num] = _extract_objstm_objects(os_dct, os_payload, os_aux)
        os_target = objstm_cache[objstm_num].get(inner)
        if os_target and os_target[0] == "int" and isinstance(os_target[1], int):
            cand = os_target[1]
            if cand >= 0 and s_start + cand <= n:
                after = _skip_pdf_ws_comments(raw_pdf, s_start + cand)
                if raw_pdf[after:after + 9] == b"endstream":
                    return cand
    if int_fallback_box[0] is None:
        int_fallback_box[0] = _scan_indirect_int_objects(raw_pdf)
    for cand_pos, cand_len in reversed(int_fallback_box[0].get(inner, [])):
        if cand_len >= 0 and s_start + cand_len <= n:
            after = _skip_pdf_ws_comments(raw_pdf, s_start + cand_len)
            if raw_pdf[after:after + 9] == b"endstream" and cand_pos >= after + 9:
                return cand_len
    return None


def _pdf_has_local_file_uri(raw_pdf: bytes) -> bool:
    xref_offsets, xref_compressed = _parse_pdf_xref_all(raw_pdf)
    objstm_cache: dict[int, dict[tuple[int, int], tuple[str, object]]] = {}
    int_fallback_box: list[dict[tuple[int, int], list[tuple[int, int]]] | None] = [None]
    preloaded_ints: dict[tuple[int, int], int] = {}
    n = len(raw_pdf)
    objects: dict[tuple[int, int], tuple[str, object]] = {}

    for _attempt in range(2):
        objects = {}
        objstm_queue: list[tuple[dict[bytes, tuple[str, object]], bytes]] = []
        unresolved_len_refs: set[tuple[int, int]] = set()
        pos = 0
        while pos < n:
            pos = _skip_pdf_ws_comments(raw_pdf, pos)
            if pos >= n:
                break
            hdr = _parse_pdf_obj_header_at(raw_pdf, pos)
            if hdr is not None:
                obj_key, after_hdr = hdr
                val, cur = _parse_pdf_value(raw_pdf, after_hdr)
                if val is not None:
                    objects[obj_key] = val
                cur = _skip_pdf_ws_comments(raw_pdf, cur)
                if (
                    val is not None
                    and val[0] == "dict"
                    and isinstance(val[1], dict)
                    and raw_pdf[cur:cur + 6] == b"stream"
                    and cur + 6 < n
                    and raw_pdf[cur + 6] in (10, 13)
                ):
                    s_start = cur + 8 if raw_pdf[cur + 6:cur + 8] == b"\r\n" else cur + 7
                    dct = val[1]
                    len_node = dct.get(b"Length")
                    length = _resolve_stream_length(
                        len_node, s_start, raw_pdf, objects, xref_offsets,
                        xref_compressed, objstm_cache, preloaded_ints, int_fallback_box,
                    )
                    if length is not None and length >= 0 and s_start + length <= n:
                        payload = raw_pdf[s_start:s_start + length]
                        after = _skip_pdf_ws_comments(raw_pdf, s_start + length)
                        cur = after + 9 if raw_pdf[after:after + 9] == b"endstream" else s_start + length
                    else:
                        if len_node and len_node[0] == "ref" and isinstance(len_node[1], tuple):
                            unresolved_len_refs.add(len_node[1])
                        end_m = _PDF_ENDSTREAM_RE.search(raw_pdf, s_start)
                        if end_m:
                            payload = raw_pdf[s_start:end_m.start()]
                            cur = end_m.end()
                        else:
                            payload = b""
                            cur = n
                    if dct.get(b"Type") == ("name", b"ObjStm"):
                        objstm_queue.append((dct, payload))
                pos = max(cur, after_hdr)
                continue
            ch = raw_pdf[pos]
            if ch in (40, 60, 91, 47):
                _, nxt = _parse_pdf_value(raw_pdf, pos)
                pos = nxt if nxt > pos else pos + 1
            elif ch in _PDF_DELIMS:
                pos += 1
            else:
                while pos < n and raw_pdf[pos] not in _PDF_DELIMS:
                    pos += 1

        for dct, payload in objstm_queue:
            objects.update(_extract_objstm_objects(dct, payload, objects))

        newly_resolved = {
            k: v[1] for k in unresolved_len_refs
            if (v := objects.get(k)) is not None and v[0] == "int" and isinstance(v[1], int)
        }
        if newly_resolved and _attempt == 0:
            preloaded_ints.update(newly_resolved)
            continue
        break

    def _resolve_uri_val(node: tuple[str, object]) -> bytes | None:
        seen: set[tuple[int, int]] = set()
        cur_node: tuple[str, object] | None = node
        for _ in range(16):
            if cur_node is None:
                return None
            if cur_node[0] == "str" and isinstance(cur_node[1], bytes):
                return cur_node[1]
            if cur_node[0] == "ref" and isinstance(cur_node[1], tuple):
                ref_key = cur_node[1]
                if ref_key in seen:
                    return None
                seen.add(ref_key)
                cur_node = objects.get(ref_key)
                continue
            return None
        return None

    def _walk(node: tuple[str, object], depth: int = 0) -> bool:
        if depth > 40:
            return False
        kind, inner = node
        if kind == "dict" and isinstance(inner, dict):
            if b"URI" in inner:
                decoded = _resolve_uri_val(inner[b"URI"])
                if decoded is not None and _pdf_string_is_file_uri(decoded):
                    return True
            for sub in inner.values():
                if _walk(sub, depth + 1):
                    return True
        elif kind == "array" and isinstance(inner, list):
            for sub in inner:
                if _walk(sub, depth + 1):
                    return True
        return False

    return any(_walk(obj_val) for obj_val in objects.values())


def _svg_csp_problems(svg_raw: str) -> list[str]:
    """Validate an SVG document via parsed XML elements, attributes, and processing instructions."""
    problems: list[str] = []
    url_re = re.compile(r"(?:https?:|//|javascript:|data:)", re.I)

    def _on_pi(target: str, data: str) -> None:
        if target.lower() == "xml-stylesheet":
            problems.append("disallowed <?xml-stylesheet?> processing instruction")
        elif url_re.search(data or ""):
            problems.append("external or unsafe URL in <?%s?> processing instruction" % target)

    def _on_doctype(_name: str, system_id: str | None, public_id: str | None, _has_internal: bool) -> None:
        if system_id or public_id:
            problems.append("external DOCTYPE declaration")

    try:
        parser = expat.ParserCreate()
        parser.ProcessingInstructionHandler = _on_pi
        parser.StartDoctypeDeclHandler = _on_doctype
        parser.Parse(svg_raw.encode("utf-8"), True)
    except expat.ExpatError as exc:
        return ["invalid XML (%s)" % exc]

    try:
        root = ET.fromstring(svg_raw)
    except ET.ParseError as exc:
        return ["invalid XML (%s)" % exc]
    if root.tag.rsplit("}", 1)[-1].lower() != "svg":
        problems.append("root element is <%s>, expected <svg>" % root.tag.rsplit("}", 1)[-1])
    for elem in root.iter():
        tag = elem.tag.rsplit("}", 1)[-1].lower()
        if tag in ("script", "style", "foreignobject"):
            problems.append("disallowed <%s> element" % tag)
        for attr_key, attr_val in elem.attrib.items():
            attr = attr_key.rsplit("}", 1)[-1].lower()
            val = (attr_val or "").strip()
            if attr == "style":
                problems.append("inline style attribute on <%s>" % tag)
            elif attr.startswith("on"):
                problems.append("inline event handler %s on <%s>" % (attr, tag))
            elif url_re.search(val):
                problems.append("external or unsafe URL in %s on <%s>" % (attr, tag))
    return problems


_PNG_STD_BINARY_CHUNKS = frozenset({
    b"IHDR", b"IDAT", b"IEND", b"PLTE", b"tRNS", b"gAMA", b"cHRM",
    b"sRGB", b"pHYs", b"bKGD", b"sBIT", b"hIST", b"tIME",
})
_PNG_MAX_META_BYTES = 1 * 1024 * 1024
_PNG_MAX_IMAGE_BYTES = 64 * 1024 * 1024
_PNG_COLOR_CHANNELS = {
    0: (1, (1, 2, 4, 8, 16)),
    2: (3, (8, 16)),
    3: (1, (1, 2, 4, 8)),
    4: (2, (8, 16)),
    6: (4, (8, 16)),
}
_PNG_ADAM7_PASSES = (
    (0, 0, 8, 8),
    (4, 0, 8, 8),
    (0, 4, 4, 8),
    (2, 0, 4, 4),
    (0, 2, 2, 4),
    (1, 0, 2, 2),
    (0, 1, 1, 2),
)


_BCP47_RE = re.compile(
    r"\A(?:"
    r"(?:[A-Za-z]{2,3}(?:-[A-Za-z]{3}){0,3}|[A-Za-z]{4}|[A-Za-z]{5,8})"
    r"(?:-[A-Za-z]{4})?"
    r"(?:-(?:[A-Za-z]{2}|[0-9]{3}))?"
    r"(?:-(?:[A-Za-z0-9]{5,8}|[0-9][A-Za-z0-9]{3}))*"
    r"(?:-[0-9A-WY-Za-wy-z](?:-[A-Za-z0-9]{2,8})+)*"
    r"(?:-x(?:-[A-Za-z0-9]{1,8})+)?"
    r"|x(?:-[A-Za-z0-9]{1,8})+"
    r"|en-GB-oed|i-(?:ami|bnn|default|enochian|hak|klingon|lux|mingo|navajo|pwn|tao|tay|tsu)"
    r"|sgn-(?:BE-FR|BE-NL|CH-DE)"
    r")\Z",
    re.I,
)


def _valid_png_keyword(kw: bytes) -> bool:
    if not (1 <= len(kw) <= 79):
        return False
    if kw[0] == 0x20 or kw[-1] == 0x20 or b"  " in kw:
        return False
    return all((0x20 <= b <= 0x7E) or (0xA1 <= b <= 0xFF) for b in kw)


def _bounded_zlib_decompress(chunks: list[bytes], max_bytes: int) -> tuple[bytes, str | None]:
    """Decompress zlib stream incrementally with a strict output byte cap (never passing max_length=0)."""
    if max_bytes < 0:
        return b"", "decompression budget exceeded"
    dec = zlib.decompressobj()
    out_parts: list[bytes] = []
    total = 0
    try:
        for chunk in chunks:
            if not chunk:
                continue
            if dec.eof:
                return b"".join(out_parts), "trailing data after zlib stream"
            limit = max_bytes + 1 - total
            piece = dec.decompress(chunk, limit)
            total += len(piece)
            out_parts.append(piece)
            if total > max_bytes or dec.unconsumed_tail:
                return b"".join(out_parts)[:max_bytes], "decompressed payload exceeds %d-byte limit" % max_bytes
        tail = dec.flush()
        total += len(tail)
        out_parts.append(tail)
        if total > max_bytes:
            return b"".join(out_parts)[:max_bytes], "decompressed payload exceeds %d-byte limit" % max_bytes
    except zlib.error:
        return b"".join(out_parts)[:max_bytes], "corrupt zlib stream"
    if not dec.eof or dec.unused_data:
        return b"".join(out_parts), "incomplete or trailing zlib stream"
    return b"".join(out_parts), None


def _png_scanline_layout(ihdr: bytes) -> tuple[list[tuple[int, int]] | None, int | None, str | None]:
    """Validate 13-byte IHDR and return ([(rows, row_bytes_with_filter), ...], total_bytes, error)."""
    width, height, bit_depth, color_type, compression, filter_method, interlace = struct.unpack(">IIBBBBB", ihdr)
    if not (0 < width < 0x80000000 and 0 < height < 0x80000000):
        return None, None, "non-positive or out-of-range PNG dimensions"
    if compression != 0:
        return None, None, "unsupported PNG compression method %d" % compression
    if filter_method != 0:
        return None, None, "unsupported PNG filter method %d" % filter_method
    if interlace not in (0, 1):
        return None, None, "unsupported PNG interlace method %d" % interlace
    spec = _PNG_COLOR_CHANNELS.get(color_type)
    if spec is None or bit_depth not in spec[1]:
        return None, None, "invalid PNG color_type=%d / bit_depth=%d" % (color_type, bit_depth)
    channels = spec[0]
    passes: list[tuple[int, int]] = []
    if interlace == 0:
        stride = 1 + (width * channels * bit_depth + 7) // 8
        passes.append((height, stride))
    else:
        for x0, y0, dx, dy in _PNG_ADAM7_PASSES:
            if width > x0 and height > y0:
                pw = (width - x0 + dx - 1) // dx
                ph = (height - y0 + dy - 1) // dy
                stride = 1 + (pw * channels * bit_depth + 7) // 8
                passes.append((ph, stride))
    total_bytes = sum(rows * stride for rows, stride in passes)
    return passes, total_bytes, None


def _png_inspect(raw_bytes: bytes) -> tuple[list[str], str]:
    """Validate PNG structure (signature, chunk CRCs, IHDR layout, bounded IDAT/text inflation, IEND) and extract metadata."""
    problems: list[str] = []
    meta_parts: list[str] = []
    if len(raw_bytes) < 33 or raw_bytes[:8] != b"\x89PNG\r\n\x1a\n":
        return ["invalid PNG signature"], ""

    n = len(raw_bytes)
    pos = 8
    chunk_index = 0
    saw_ihdr = False
    saw_iend = False
    ihdr_passes: list[tuple[int, int]] | None = None
    expected_idat_len: int | None = None
    idat_chunks: list[bytes] = []
    meta_remaining = _PNG_MAX_META_BYTES

    while pos < n:
        if saw_iend:
            problems.append("trailing bytes after IEND")
            break
        if pos + 12 > n:
            problems.append("truncated PNG chunk header")
            break
        length = struct.unpack(">I", raw_bytes[pos : pos + 4])[0]
        ctype = raw_bytes[pos + 4 : pos + 8]
        if length >= 0x80000000 or pos + 12 + length > n:
            problems.append("truncated PNG chunk %r" % ctype)
            break
        if not all((65 <= b <= 90) or (97 <= b <= 122) for b in ctype):
            problems.append("invalid PNG chunk type %r" % ctype)
            break
        payload = raw_bytes[pos + 8 : pos + 8 + length]
        expected_crc = struct.unpack(">I", raw_bytes[pos + 8 + length : pos + 12 + length])[0]
        actual_crc = zlib.crc32(raw_bytes[pos + 4 : pos + 8 + length]) & 0xFFFFFFFF
        if actual_crc != expected_crc:
            problems.append("PNG CRC mismatch in %s" % ctype.decode("ascii"))
        pos += 12 + length

        if chunk_index == 0:
            if ctype != b"IHDR" or length != 13:
                problems.append("first PNG chunk must be 13-byte IHDR")
            else:
                saw_ihdr = True
                ihdr_passes, expected_idat_len, ihdr_err = _png_scanline_layout(payload)
                if ihdr_err:
                    problems.append(ihdr_err)
        elif ctype == b"IHDR":
            problems.append("duplicate IHDR chunk")
        elif ctype == b"IDAT":
            idat_chunks.append(payload)
        elif ctype == b"IEND":
            if length != 0:
                problems.append("non-empty IEND chunk")
            saw_iend = True
        elif ctype == b"tEXt":
            if b"\x00" in payload:
                kw, text_bytes = payload.split(b"\x00", 1)
                if not _valid_png_keyword(kw):
                    problems.append("invalid tEXt keyword")
                if b"\x00" in text_bytes:
                    problems.append("embedded NUL in tEXt text")
                meta_parts.append(kw.decode("latin-1"))
                meta_parts.append(text_bytes.decode("latin-1"))
            else:
                problems.append("malformed tEXt chunk (missing NUL separator)")
                meta_parts.append(payload.decode("latin-1"))
        elif ctype == b"zTXt":
            if b"\x00" in payload:
                kw, rest = payload.split(b"\x00", 1)
                if not _valid_png_keyword(kw):
                    problems.append("invalid zTXt keyword")
                meta_parts.append(kw.decode("latin-1"))
                if len(rest) >= 1 and rest[0] == 0:
                    dec_bytes, dec_err = _bounded_zlib_decompress([rest[1:]], meta_remaining)
                    meta_remaining = max(0, meta_remaining - len(dec_bytes))
                    if dec_err:
                        problems.append("zTXt: " + dec_err)
                        meta_parts.append(dec_bytes.decode("latin-1"))
                        meta_parts.append(rest[1:].decode("latin-1"))
                    else:
                        if b"\x00" in dec_bytes:
                            problems.append("embedded NUL in zTXt text")
                        meta_parts.append(dec_bytes.decode("latin-1"))
                else:
                    problems.append("unsupported zTXt compression method")
                    meta_parts.append(rest.decode("latin-1"))
            else:
                problems.append("malformed zTXt chunk")
                meta_parts.append(payload.decode("latin-1"))
        elif ctype == b"iTXt":
            parts = payload.split(b"\x00", 1)
            if len(parts) == 2 and len(parts[1]) >= 2:
                kw, tail = parts
                if not _valid_png_keyword(kw):
                    problems.append("invalid iTXt keyword")
                meta_parts.append(kw.decode("latin-1"))
                comp_flag, comp_method = tail[0], tail[1]
                if comp_flag not in (0, 1):
                    problems.append("invalid iTXt compression flag %d" % comp_flag)
                if comp_method != 0:
                    problems.append("unsupported iTXt compression method %d" % comp_method)
                rest = tail[2:]
                sub = rest.split(b"\x00", 2)
                if len(sub) == 3:
                    lang, trans_kw, text_bytes = sub
                    try:
                        lang_str = lang.decode("ascii")
                        if lang_str and not _BCP47_RE.match(lang_str):
                            problems.append("invalid BCP 47 iTXt language tag %r" % lang_str)
                        meta_parts.append(lang_str)
                    except UnicodeDecodeError:
                        problems.append("invalid ASCII in iTXt language tag")
                        meta_parts.append(lang.decode("utf-8", "replace"))
                    try:
                        meta_parts.append(trans_kw.decode("utf-8"))
                    except UnicodeDecodeError:
                        problems.append("invalid UTF-8 in iTXt translated keyword")
                        meta_parts.append(trans_kw.decode("utf-8", "replace"))
                    if comp_flag == 1 and comp_method == 0:
                        dec_bytes, dec_err = _bounded_zlib_decompress([text_bytes], meta_remaining)
                        meta_remaining = max(0, meta_remaining - len(dec_bytes))
                        if dec_err:
                            problems.append("iTXt: " + dec_err)
                            meta_parts.append(dec_bytes.decode("utf-8", "replace"))
                            meta_parts.append(text_bytes.decode("utf-8", "replace"))
                        else:
                            if b"\x00" in dec_bytes:
                                problems.append("embedded NUL in iTXt text")
                            try:
                                meta_parts.append(dec_bytes.decode("utf-8"))
                            except UnicodeDecodeError:
                                problems.append("invalid UTF-8 in iTXt text")
                                meta_parts.append(dec_bytes.decode("utf-8", "replace"))
                    else:
                        if b"\x00" in text_bytes:
                            problems.append("embedded NUL in iTXt text")
                        try:
                            meta_parts.append(text_bytes.decode("utf-8"))
                        except UnicodeDecodeError:
                            problems.append("invalid UTF-8 in iTXt text")
                            meta_parts.append(text_bytes.decode("utf-8", "replace"))
                else:
                    problems.append("malformed iTXt chunk")
                    meta_parts.append(rest.decode("utf-8", "replace"))
            else:
                problems.append("malformed iTXt chunk")
                meta_parts.append(payload.decode("utf-8", "replace"))
        elif ctype not in _PNG_STD_BINARY_CHUNKS:
            meta_parts.append(payload.decode("utf-8", "replace"))

        chunk_index += 1

    if not saw_ihdr:
        problems.append("missing IHDR chunk")
    if not idat_chunks:
        problems.append("missing IDAT chunk")
    elif expected_idat_len is not None and ihdr_passes is not None:
        if expected_idat_len > _PNG_MAX_IMAGE_BYTES:
            problems.append("PNG decoded image size (%d bytes) exceeds %d-byte limit" % (expected_idat_len, _PNG_MAX_IMAGE_BYTES))
        else:
            decoded_idat, idat_err = _bounded_zlib_decompress(idat_chunks, expected_idat_len)
            if idat_err:
                problems.append("IDAT: " + idat_err)
            elif len(decoded_idat) != expected_idat_len:
                problems.append("decoded IDAT length %d does not match IHDR layout %d" % (len(decoded_idat), expected_idat_len))
            else:
                off = 0
                bad_filter = False
                for rows, stride in ihdr_passes:
                    for _ in range(rows):
                        if decoded_idat[off] > 4:
                            bad_filter = True
                            break
                        off += stride
                    if bad_filter:
                        break
                if bad_filter:
                    problems.append("invalid PNG scanline filter type")
    if not saw_iend:
        problems.append("missing IEND chunk")

    return problems, "\n".join(meta_parts)


def read(rel: str) -> str:
    with open(os.path.join(DIST, rel), encoding="utf-8") as fh:
        return fh.read()


def main() -> int:
    fails = []
    checks = 0
    if PRIVATE_DENYLIST and os.path.isfile(PRIVATE_DENYLIST):
        with open(PRIVATE_DENYLIST, encoding="utf-8") as fh:
            private = json.load(fh)
        FORBIDDEN.update(private)
        print("private deny-list: %d entries" % len(private))
    elif "--require-private" in sys.argv[1:]:
        print("FAIL private deny-list not found; do not deploy. Set FLOODLEAN_PRIVATE_DENYLIST.", file=sys.stderr)
        return 1
    else:
        print("private deny-list: not configured")

    def check(cond: bool, msg: str) -> None:
        nonlocal checks
        checks += 1
        if not cond:
            fails.append(msg)

    for name in REQUIRED:
        check(os.path.isfile(os.path.join(DIST, name)), "missing required file: " + name)
    if fails:
        for f in fails:
            print("FAIL", f, file=sys.stderr)
        return 1
    for svg_name in ("favicon.svg", "logo.svg", "logo-light.svg", "logo-dark.svg"):
        svg_path = os.path.join(DIST, svg_name)
        if os.path.isfile(svg_path):
            svg_probs = _svg_csp_problems(read(svg_name))
            check(not svg_probs, "%s: %s" % (svg_name, "; ".join(svg_probs)))

    pages = []
    for folder, _, files in os.walk(DIST):
        for fn in files:
            if fn.endswith(".html"):
                pages.append(os.path.relpath(os.path.join(folder, fn), DIST).replace(os.sep, "/"))
    pages.sort()
    scans, texts = {}, {}
    for page in pages:
        text = read(page)
        texts[page] = text
        sc = Scan()
        sc.feed(text)
        sc.close()
        scans[page] = sc
        fails.extend("%s: %s" % (page, p) for p in sc.problems)
        check(not sc.stack, "%s: unclosed tags %s" % (page, sc.stack))
        check(not sc.inline_script, page + ": inline <script> violates CSP")
        check(not sc.inline_style, page + ": inline <style> violates CSP")
        check(not sc.ext_assets, "%s: third-party asset origin %s" % (page, sc.ext_assets))
        dup = {i for i in sc.ids if sc.ids.count(i) > 1}
        check(not dup, "%s: duplicate ids %s" % (page, sorted(dup)))
        check('<h1' in text and 'lang="en"' in text and 'name="viewport"' in text, page + ": missing h1 / lang / viewport")
        check(text.count("<h1") == 1, page + ": must have exactly one h1")
        # locked masthead
        check(WORDMARK in text, page + ": wordmark missing")
        check('class="brand-mark"' in text, page + ": Hydrograph Proof Seal brand mark missing")
        canon = SITE + "/"
        if page != "index.html":
            canon += page if page.startswith(("papers/", "articles/")) else page[:-5]
        check(re.findall(r'<link rel="canonical" href="([^"]+)">', text) == [canon], page + ": canonical URL")
        check(re.findall(r'<meta property="og:url" content="([^"]+)">', text) == [canon], page + ": og:url")
        check(re.findall(r'<meta property="og:site_name" content="([^"]+)">', text) == [SITE_NAME], page + ": og:site_name")
        check(f'href="{GH}"' in text, page + ": footer source link")
        check("Published by" in text and "FloodProofs.com" in text, page + ": neutral FloodProofs.com footer attribution missing")
        header_html = text.split("<header", 1)[1].split("</header>", 1)[0] if "<header" in text else ""
        footer_html = text.rsplit("<footer", 1)[-1] if "<footer" in text else ""
        chrome_html = header_html + "\n" + footer_html
        check("Hard Wall" not in chrome_html and "HEC-Commander" not in chrome_html
              and "CLB Engineering" not in chrome_html and "clbengineering.com" not in chrome_html,
              page + ": retired technical jargon or lineage still present in site chrome")
        if not page.startswith("papers/"):
            check("Hard Wall" not in text and "HEC-Commander" not in text
                  and "CLB Engineering" not in text and "clbengineering.com" not in text,
                  page + ": neutral ground violation on site page")
        check("OPEN FLOOD SCIENCE &amp; GIS" in text, page + ": OPEN FLOOD SCIENCE & GIS masthead pill missing")
        check("AI-NATIVE DEFAULT" not in text, page + ": retired AI-NATIVE DEFAULT masthead pill still present")
        check(('<p class="tagline">' + TAGLINE + "</p>") in text, page + ": exact tagline missing under wordmark")
        check(WORDMARK in text and TAGLINE in text and text.index(WORDMARK) < text.index(TAGLINE),
              page + ": tagline must follow wordmark")
        prefix = "../" * page.count("/")
        nav_hrefs = [h for h, _ in scans[page].nav_links]
        check(nav_hrefs == [prefix + h for h, _ in NAV_EXPECTED], "%s: primary nav mismatch %s" % (page, nav_hrefs))
        check('id="theme"' in text, page + ": theme toggle missing")
        # upstream credit: every prose mention on site-owned pages (and flagship Paper 8)
        # carries the exact credit (BibTeX literal title {{OpenSWMM Engine}} excluded);
        # community preprint bodies in papers/*.html carry authors' own verbatim license/NOTICE
        # text (for example Apache-2.0 copyright lines), so check their site chrome only.
        if not page.startswith("papers/") or page == "papers/floodproofs-flagship.html":
            bare = len(re.findall(r"OpenSWMM Engine(?!, developed by HydroCouple|\}\})", text))
            check(bare == 0, page + ": 'OpenSWMM Engine' without exact upstream credit x%d" % bare)
        else:
            bare_chrome = len(re.findall(r"OpenSWMM Engine(?!, developed by HydroCouple|\}\})", chrome_html))
            check(bare_chrome == 0, page + ": 'OpenSWMM Engine' without exact upstream credit in chrome x%d" % bare_chrome)

    # nav labels (checked on the index markup)
    for href, label in NAV_EXPECTED:
        check(('href="%s"' % href) in texts["index.html"] and (">%s</a>" % label) in texts["index.html"],
              "index.html: nav entry %s (%s) missing" % (label, href))
    for page, sc in scans.items():
        if page in dict(NAV_EXPECTED):
            cur = [h for h, c in sc.nav_links if c == "page"]
            check(cur == [page], "%s: aria-current mismatch %s" % (page, cur))

    # internal link check
    linkcount = 0
    for page, sc in scans.items():
        for ref in sc.hrefs + sc.srcs:
            u = urlparse(ref)
            if u.scheme in ("http", "https"):
                if u.scheme != "https":
                    fails.append("%s: non-https link %s" % (page, ref))
                if u.netloc == SITE_HOST:  # canonical self-links resolve to local files
                    path = u.path.strip("/") or "index"
                else:
                    continue
            elif u.scheme == "mailto" and u.path.lower() == SUBMIT_EMAIL and u.query in ("", "subject=FloodProofs%20Submission"):
                continue
            elif u.scheme:
                fails.append("%s: unexpected scheme %s" % (page, ref))
                continue
            else:
                path = u.path
            linkcount += 1
            if path == "":
                target = page
            else:
                p = unquote(path)
                if p.startswith("/"):
                    p = p.lstrip("/")
                elif "/" in page and not (u.scheme in ("http", "https")):
                    p = os.path.normpath(os.path.join(os.path.dirname(page), p)).replace(os.sep, "/")
                if p == "":
                    p = "index.html"
                if not os.path.splitext(p)[1]:
                    p += ".html"  # clean URLs (the web server tries {path}.html)
                target = p
            if not os.path.isfile(os.path.join(DIST, target)):
                fails.append("%s: broken link %s -> %s" % (page, ref, target))
                continue
            if u.fragment and target.endswith(".html") and u.fragment not in scans[target].ids:
                fails.append("%s: broken anchor %s in %s" % (page, ref, target))
    checks += linkcount
    print("internal links/assets checked: %d" % linkcount)

    # forbidden strings across ALL files, and bytecode
    pyc = []
    scanned = 0
    for folder, dirs, files in os.walk(DIST):
        for name in files:
            full = os.path.join(folder, name)
            rel = os.path.relpath(full, DIST).replace(os.sep, "/")
            if name.endswith((".pyc", ".pyo")) or "__pycache__" in folder:
                pyc.append(rel)
            with open(full, "rb") as fh:
                raw_bytes = fh.read()
            if name.endswith(".pdf"):
                check(raw_bytes.startswith(b"%PDF-") and len(raw_bytes) > 20_000
                      and not _pdf_has_local_file_uri(raw_bytes),
                      "%s: invalid PDF artifact or local file:// URI" % rel)
                scanned += 1
                continue
            if name.endswith(".png"):
                png_probs, png_meta = _png_inspect(raw_bytes)
                check(not png_probs, "%s: %s" % (rel, "; ".join(png_probs)))
                data = png_meta if not png_probs else raw_bytes.decode("utf-8", "replace") + "\n" + png_meta
            else:
                data = raw_bytes.decode("utf-8", "replace")
            data_lower = data.lower()
            no_screening = re.sub(
                r"<details><summary>Review Panel Screening</summary>.*?</details>", "", data, flags=re.S
            )
            scanned += 1
            for label, token in FORBIDDEN.items():
                checks += 1
                if label in ("retired slogan", "retired hostname", "old canonical URL"):
                    hit = token.lower() in data_lower
                elif label == "old repo URL" and rel.startswith("papers/") and rel != "papers/floodproofs-flagship.html":
                    hit = token in no_screening
                else:
                    hit = token in data
                if hit:
                    fails.append("%s: forbidden token [%s]" % (rel, label))
            checks += 1
            scrubbed = RETIRED_CERT_ALLOW.sub("", data)
            if RETIRED_CERT_RE.search(scrubbed):
                fails.append("%s: forbidden token [retired term]" % rel)
    check(not pyc, "bytecode in dist: %s" % pyc)
    print("files scanned for forbidden tokens: %d (%d tokens each)" % (scanned, len(FORBIDDEN)))

    # T13 frozen-vs-merged disclosure and Formal Proof Registry checks (proofs.html)
    check(not os.path.exists(os.path.join(DIST, "domains.html")), "dist must not emit retired domains.html (use _redirects -> /proofs)")
    d = texts["proofs.html"]
    check("Formal Proof Registry" in d and 'id="machine-index"' in d and 'id="community-proofs"' in d and 'href="proofs.json"' in d,
          "proofs.html: missing Formal Proof Registry / #machine-index / #community-proofs / proofs.json link")
    check("Planned stubs" not in d, "proofs.html: empty Planned stubs section should be removed")
    check("T13" in d and "pre-review" in d and "fixed area-proportional budget and skips storage nodes" in d and "T13b" in d,
          "proofs.html: missing qualitative frozen-vs-merged T13 disclosure")
    check("Tier A SLSA attested on main" in d and B1D2D_RUN_ID in d, "proofs.html: benchmark1d2d Tier A SLSA on main (run %s) missing" % B1D2D_RUN_ID)
    check("faer_direct_accel" in d and "PR #7" in d and "21 theorems" in d and FAER_RUN_ID in d and FAER_MERGE in d
          and GH + "/actions/runs/" + FAER_RUN_ID in d,
          "proofs.html: faer_direct_accel merged / Tier A SLSA run %s missing" % FAER_RUN_ID)
    for stale in ("Tier A CI in progress", "awaiting Tier A CI", "UNCOMPILED-LOCAL", "not yet on public", "not counted until Tier A"):
        check(stale not in d, "proofs.html: stale pre-merge copy [%s]" % stale)
    check("226 kernel-verified theorems" in d and "13 domains" in d, "proofs.html: 226 theorems / 13 domains missing")
    attested = d.split('id="attested-packs"', 2)[-1].split('<h2 id="additional-packs"')[0]
    for name, count, run, digest in TIER_A_BATCH:
        section = attested.split('<h3 id="%s">' % name)[-1].split("<h3 ")[0]
        check('<h3 id="%s">' % name in attested and "%d theorems" % count in section
              and GH + "/actions/runs/" + run in section and "/attestations/sha256:" + digest in section,
              "proofs.html: %s Tier A section, run %s or certificate missing" % (name, run))
    check('id="ep45"' in d and "29 theorems" in d and EP45_RUN_ID in d and EP45_COMMIT_SHA in d
          and GH + "/actions/runs/" + EP45_RUN_ID in d,
          "proofs.html: ep45_flow_roughness Tier A SLSA run %s missing" % EP45_RUN_ID)
    check('id="subgrid_htab_bias"' in d and "18 theorems" in d and SUBGRID_RUN_ID in d and SUBGRID_COMMIT_SHA in d
          and GH + "/actions/runs/" + SUBGRID_RUN_ID in d and GH + "/attestations/" + SUBGRID_ATTEST_ID in d,
          "proofs.html: subgrid_htab_bias Tier A SLSA run %s missing" % SUBGRID_RUN_ID)

    # Paper Hub (index.html)
    ix, isc = texts["index.html"], scans["index.html"]
    check(isc.chip_btns == CHIPS_EXPECTED, "index.html: filter chips mismatch %s" % isc.chip_btns)
    check('id="paper-search"' in ix and 'id="hero-search"' in ix and 'id="shelf"' in ix and 'id="hub-count"' in ix,
          "index.html: hero/shelf search or count controls missing")
    for page, t in texts.items():
        check('id="nav-search"' in t and 'class="nav-search"' in t, page + ": masthead search box missing")
    check('id="proofs-search"' in d and 'id="proofs-count"' in d, "proofs.html: keyword search box missing")
    check(len(isc.articles) >= 5, "index.html: too few Paper Hub entries (%d)" % len(isc.articles))
    check({c for _, c in isc.articles} == set(CHIPS_EXPECTED[1:]), "index.html: every category needs at least one entry")
    for cat in CHIPS_EXPECTED[1:]:
        n = sum(1 for _, c in isc.articles if c == cat)
        check(re.search(r'data-cat="%s"[^>]*>[^<]*\(%d\)' % (cat, n), ix) is not None, "index.html: chip count for %s != %d" % (cat, n))
    check(re.search(r'data-cat="all"[^>]*>[^<]*\(%d\)' % len(isc.articles), ix) is not None, "index.html: All chip count mismatch")
    check(len(isc.stats) == 4, "index.html: need exactly 4 snapshot counters, found %d" % len(isc.stats))
    for needle in ("<span class=\"stat-num\">226</span>", "<span class=\"stat-num\">28</span>", "C1–C8", "Chord-Newton",
                   "13 packs, each with a signed receipt", "proofs.html", "proofs.json", "ledger.html"):
        check(needle in ix, "index.html: missing %s" % needle)
    for stale in ("<span class=\"stat-num\">92</span>", "<span class=\"stat-num\">2</span>", "Tier A CI in progress",
                  "UNCOMPILED-LOCAL", "no kernel-verified label"):
        check(stale not in ix, "index.html: stale pre-merge copy [%s]" % stale)
    check(CHORD_ALL_U in ix and CHORD_DEF_U in ix, "index.html: reconciled Chord-Newton ranges missing")
    check(HERO_HEADLINE in ix, "index.html: locked hero headline missing")
    check(isc.articles[0][0] == "item-paper8-floodproofs-flagship", "index.html: Flagship monograph must be featured first on shelf")
    check("papers/floodproofs-flagship.html" in ix, "index.html: Flagship monograph direct link missing")
    check("<svg" in ix and "Ritter (1892)" in ix and "Benchmark1D2D" in ix, "index.html: Ritter (1892) SVG missing")
    check("hidden" in ix and "nojs-note" in ix, "index.html: progressive-enhancement scaffolding missing")
    for needle in ('id="pillars"', "OPEN KNOWLEDGE FACTORY", "FORMAL PROOF SYSTEM", "OPEN PAPER HUB",
                   "factory.html", "factory.json", "10-skill", "flood-science GIS"):
        check(needle in ix, "index.html: missing Knowledge Factory / Formal Proof System / GIS scope [%s]" % needle)
    # Every public email occurrence in any HTML page must sit inside <!--email_off-->...<!--/email_off--> (Cloudflare Scrape Shield + strict CSP)
    email_off_re = re.compile(r"<!--email_off-->.*?<!--/email_off-->", re.S)
    for page, t in texts.items():
        if SUBMIT_EMAIL in t:
            stripped_email_off = email_off_re.sub("", t)
            check(SUBMIT_EMAIL not in stripped_email_off,
                  "%s: %s appears outside <!--email_off-->...<!--/email_off--> (Cloudflare Scrape Shield breaks strict CSP)" % (page, SUBMIT_EMAIL))
    check("Domain packs on main" not in ix and "UNCOMPILED-LOCAL pending Tier A CI" not in ix.split('id="shelf"')[0],
          "index.html: stale status copy")

    # Ledger page
    lg = texts["ledger.html"]
    for needle in ("We publish what died, too.", "1.47&times; @ 100k", "1.98&times; @ 250k", "1.64&times; @ 500k", "24/24", "6/6",
                   "0.73&ndash;1.07&times;", "0.74&ndash;0.97&times;", "first_unjustified_step", "What it taught us", "Ordering::Auto",
                   "Chord-Newton", "2-cycle", "denominators", FAER_RUN_ID):
        check(needle in lg, "ledger.html: missing %s" % needle)
    # Chord-Newton ground truth (faer Sprint 1 report): enforce on curated hub pages (excluding dynamic community
    # shelf/index/publications/feeds/llms/community-paper pages where third-party abstracts may legitimately cite ratios)
    curated_chord_pages = {
        "ledger.html", "proofs.html", "factory.html", "collab.html", "agents.html",
        "papers/floodproofs-flagship.html",
    }
    for page, t in texts.items():
        if page not in curated_chord_pages:
            continue
        allowed = (CHORD_ALL_H, CHORD_DEF_H, CHORD_ALL_U, CHORD_DEF_U)
        if page == "papers/floodproofs-flagship.html":
            allowed = allowed + (OVERFLOW_CHECKS_U,)
        for bad in re.findall(r"0\.\d\d(?:&ndash;|–|-)\s*[01]\.\d\d(?:&times;|×)", t):
            ok = bad in allowed
            check(ok, "%s: unreconciled speed range %s" % (page, bad))
    check("Status values are as of that snapshot" not in lg and "Rendered directly from the public registry file" in lg,
          "ledger.html: ledger note must cite the live registry/campaign_ledger.json")
    ledger_rows = lg.split('id="denominators"')[1].split('id="sprint"')[0].split("<tr>")
    dogfood_rows = [r for r in ledger_rows if "<code>floodproofs-self-dogfood-2026-12-10</code>" in r]
    check(len(dogfood_rows) == 1 and ">completed</span>" in dogfood_rows[0],
          "ledger.html: self-dogfooding campaign must show completed status from live registry")
    check(">merged</span>" in lg and "staged" not in lg.split('id="denominators"')[1].split('id="sprint"')[0],
          "ledger.html: faer_direct_accel must show merged status in the denominators table")
    check(lg.count('class="ledger-card') == 2, "ledger.html: need exactly two side-by-side ledger cards")
    check("candidates 4 &middot;" in lg or "candidates 4 ·" in lg, "ledger.html: ledger denominators not rendered")

    # Collaboration policies
    cb = texts["agents.html"]
    for needle in ("AI/LLM-NATIVE DEFAULT", "AUTOMATED GATES + STEWARD OR 2 REVIEWERS", "FREEZE ONCE, REPLAY FOREVER",
                   "NO UPSTREAM HOLD DELAY", "NEUTRAL EVIDENCE PROFILES", "right of reply", "AGENT_COLLAB.md"):
        check(needle in cb, "agents.html: missing %s" % needle)
    check("/blob/main/AGENT_COLLAB.md" in cb, "agents.html: AGENT_COLLAB.md must link to main")
    # Governance 14a: FloodProofs Zenodo DOIs for Tier A + Tier R only; Tier B commit-anchored until promoted
    for needle in ("DOIs: TIER A + TIER R ONLY", "strictly for <strong>Tier A</strong>", "<strong>Tier R</strong> (reproducible Refutation Notes)",
                   "<strong>Tier B</strong> technical notes stay commit-anchored living web pages until promoted", "factory.html#doi-policy"):
        check(needle in cb, "agents.html: 14a DOI policy missing [%s]" % needle)
    check(not os.path.exists(os.path.join(DIST, "methodology.html")), "dist must not emit retired methodology.html (use _redirects -> /factory)")
    kf_html = texts["factory.html"]
    check(THESIS_HEADING in kf_html, "factory.html: locked thesis heading missing")
    for needle in ('id="machine-index"', 'href="factory.json"', 'id="factory"', 'id="pipeline"', 'id="spiral"',
                   'id="reassessment-register"', 'id="fp-spiral-t"', 'id="fp-spiral-d"',
                   'Discovery Is Never Done', 'floodproofs-reassessment-register/1',
                   'finalized_kill', 'reopened', 'promoted', 'reopen_triggers', 'evidence_checkpoint',
                   'REASSESS-0001', 'REASSESS-0002', 'REASSESS-0003',
                   'id="playbooks"', 'id="extend-factory"', 'id="reference-playbook"', 'id="skills"',
                   'id="skills-search"', 'id="skills-count"', 'id="adopt"', 'id="factory-prompt-adopt"',
                   'id="factory-prompt-extend"', 'id="factory-prompt-wave"', 'id="factory-prompt-audit"',
                   'id="backlog"', 'id="patterns"', 'id="controls"', 'id="referees"', 'id="not-proved"',
                   "<svg", "10-skill", "Layer 1", "Layer 2",
                   "playbook-hydraulics-solvers", "playbook-geospatial-terrain-gis",
                   "playbook-hydrology-coastal-frequency", "playbook-flood-ai-ml-surrogates",
                   "playbook-software-workflows-field",
                   "scripts/idea_backlog.py add", "--target-repo", "--hypothesis", "--rough-falsifier",
                   "--lane open-hydraulics-solver", "IDEA-0001", "IDEA-0004", "C1", "C8", "R-A", "R-0",
                   "Sibling-Operator Sweep", "4-STEP FUNDAMENTAL-BOUND CHALLENGE"):
        check(needle in kf_html, "factory.html: missing Knowledge Factory element [%s]" % needle)
    check("scripts/idea_backlog.py new" not in kf_html, "factory.html: invalid subcommand idea_backlog.py new found")
    for skill in ("idea-intake", "funnel-harvester", "wave-director", "stage0-discovery", "stage0-triage",
                  "empirical-diff-probe", "lean-formalize-and-gate", "adversarial-referee",
                  "paper-claim-map-and-pdf", "upstream-pr-etiquette"):
        check(skill in kf_html, "factory.html: missing skill link [%s]" % skill)
    check("7-skill" not in kf_html and "7-skill" not in cb and "7-skill" not in texts["preprints.html"],
          "stale 7-skill reference found on factory/agents/preprints")
    check('id="doi-policy"' in kf_html and "strictly for Tier A" in kf_html.replace("<strong>", "").replace("</strong>", ""),
          "factory.html: 14a DOI policy section missing")
    for needle in ("Tier R", "Refutation Notes: reproducible negative results", "No FloodProofs DOI",
                   "commit-anchored living web page until promoted", "Minted on release"):
        check(needle in kf_html, "factory.html: 14a tier table missing [%s]" % needle)
    check(kf_html.count("Minted on release") == 2, "factory.html: exactly Tier A and Tier R mint a FloodProofs DOI")
    # Neutral open-science footer & exact upstream credit stay intact
    for page, t in texts.items():
        check("rather than promoting commercial products" in t, page + ": neutral non-commercial footer wording missing")
    check(UPSTREAM in texts["preprints.html"] and UPSTREAM in texts["proofs.html"] and UPSTREAM in texts["index.html"],
          "exact upstream credit must appear on index, proofs and preprints")
    check("FL-2026-0001" in texts["preprints.html"] and "papers/floodproofs-flagship.html" in texts["preprints.html"],
          "preprints.html: Paper 8 flagship row missing")
    check("Open Discussions" in cb, "agents.html: discussions link missing")

    # The page for people, and the old anchors that now point at the protocol page
    co = texts["collab.html"]
    for needle in ("Why publish here", "What we check", "What we do not judge", "Right of reply", "Report a problem", "one human moderator"):
        check(needle in co, "collab.html: missing %s" % needle)
    for a in ("policies", "why", "channels", "handoff", "guardrails", "start"):
        check('id="%s"><a href="agents.html#%s"' % (a, a) in co and 'id="%s"' % a in cb, "collab.html: old anchor #%s lost" % a)

    # Neutral Preprints archive (replaces retired Ecosystem / publications.html)
    check(not os.path.exists(os.path.join(DIST, "publications.html")),
          "dist must not emit retired publications.html (use _redirects -> /preprints)")
    pb = texts["preprints.html"]
    check("28 isolated Lean 4 domain packs" in pb and "27 isolated Lean 4" not in pb and "26 isolated Lean 4" not in pb and "25 isolated Lean 4" not in pb and "24 isolated Lean 4" not in pb and "23 isolated Lean 4" not in pb and "22 isolated Lean 4" not in pb and "21 isolated Lean 4" not in pb and "20 isolated Lean 4" not in pb and "19 isolated Lean 4" not in pb and "18 isolated Lean 4" not in pb and "17 isolated Lean 4" not in pb and "16 isolated Lean 4" not in pb and "11 isolated Lean 4" not in pb and "10 isolated Lean 4" not in pb, "preprints.html: stale pack count")
    check('href="proofs.html"' in pb and 'href="proofs.json"' in pb and 'href="ledger.html"' in pb,
          "preprints.html: links to Proofs registry, proofs.json, or Ledger missing")
    if 'id="pub-shelf"' in pb:
        check('id="pub-search"' in pb, "preprints.html: community keyword search box missing")
    rust_article = texts.get("articles/extracting-rust-hydraulics-into-lean4.html", "")
    check(not re.search(r"All \d+ Lean 4|isolated Lean 4 packages", rust_article),
          "extracting-rust-hydraulics-into-lean4.html: states a pack total; that belongs on the registry page")

    # Paper 8 flagship monograph page
    p8 = texts["papers/floodproofs-flagship.html"]
    for needle in ("MAINTAINER-ATTRIBUTION-HOLD", "What Lean Does NOT Prove", 'id="claim-map"',
                   'id="ai-disclosure"', 'id="references-bib"', "floodproofs-flagship.bib", "floodproofs-flagship.md",
                   "Machine-Validated Mathematical Exploration in Pursuit of Better Flood Science",
                   "AUTO_MIXED_MIN_ROWS = 400_000", "1.923", "2.128", "ACCEPT-FOR-PUBLICATION"):
        check(needle in p8, "papers/floodproofs-flagship.html: missing %s" % needle)
    check(len(re.findall(r'<strong><code>CM-\d\d</code></strong>', p8)) == 35,
          "papers/floodproofs-flagship.html: expected 35 CLAIM_MAP rows")

    # Submission pages: the promises made to contributors
    su, sc_ = texts["submit.html"], texts["screening.html"]
    for needle in ('id="agent-prompt"', "There is no upload form", "Only the work itself, on a flood-science topic.", "No paper needed.",
                   "Your name is optional", "Within 24 hours", "Automatic posting is off", "CC BY 4.0", "not peer review",
                   "never invent it", "github.com/gpt-cmdr/floodproofs-preprints",
                   'id="agent-prompt-software"', "An open-source project", "LLM-assisted welcome", 'href="#software"',
                   'id="agent-prompt-article"', "An article or field note", 'href="#article"',
                   "Whether AI wrote the code, docs, or tests is never a strike against posting.", "init software",
                   "Not provided", "P.E. seal", "reproducible tests or benchmarks"):
        check(needle in su, "submit.html: missing %s" % needle)
    check(su.count('<article class="card') == 6, "submit.html: need exactly six contribution paths")
    check("same day" not in su and "same day" not in ix, "do not promise a same-day answer until it has been measured")
    for needle in ("strict about honesty and silent about importance", "What we do not judge", "What stops a post", "Appeal", "Under question",
                   "Open-source software", "Whether AI wrote the code, docs, or tests is never a strike against posting.",
                   "Does the public repository exist", "properly licensed and credited"):
        check(needle in sc_, "screening.html: missing %s" % needle)
    check(all("FloodProofs Review Panel" in page for page in (su, sc_)), "submit/screening: panel name")
    check("one human moderator" in su and "one human moderator" in sc_, "submit/screening: panel make-up missing")
    check('href="submit.html">Submit your work' in ix, "index.html: submit button missing")
    check('href="articles.html">All articles' in ix and 'href="submit.html#article">Submit an article' in ix,
          "index.html: homepage articles strip missing")

    # Editorial Desk (/articles, /articles/<slug>.html, /feeds/articles.xml)
    art_index = texts["articles.html"]
    article_pages = sorted(p for p in pages if p.startswith("articles/"))
    check(len(article_pages) >= 1, "articles/: expected at least one published editorial article")
    for needle in ("Articles &amp; Field Notes", "HUMAN EDITORIAL", "Epistemic separation",
                   'id="featured-article"', 'id="art-grid"', 'href="feeds/articles.xml"'):
        check(needle in art_index, "articles.html: missing %s" % needle)
    for ap in article_pages:
        at = texts[ap]
        check(f'href="{ap}"' in art_index, "articles.html: missing link to %s" % ap)
        check("HUMAN EDITORIAL" in at and "Epistemic Scope" in at, "%s: missing editorial epistemic scope" % ap)
        cur_art = [h for h, c in scans[ap].nav_links if c == "page"]
        check(cur_art == ["../articles.html"], "%s: Articles nav should be aria-current=page (got %s)" % (ap, cur_art))

    # Email submission alternative on /submit
    check(SUBMIT_EMAIL in su and 'id="email"' in su and f'href="mailto:{SUBMIT_EMAIL}' in su,
          "submit.html: email submission alternative missing")

    # RSS 2.0 feed for editorial articles
    rss_raw = read("feeds/articles.xml")
    try:
        rss_root = ET.fromstring(rss_raw)
    except ET.ParseError as exc:
        rss_root = None
        fails.append("feeds/articles.xml: invalid XML (%s)" % exc)
    if rss_root is not None:
        rss_items = rss_root.findall("./channel/item")
        rss_links = [el.findtext("link", "") for el in rss_items]
        check(len(rss_items) == len(article_pages),
              "feeds/articles.xml: item count %d != article pages %d" % (len(rss_items), len(article_pages)))
        check(set(rss_links) == {SITE + "/" + ap for ap in article_pages},
              "feeds/articles.xml: item links mismatch generated article pages")

    # Headers, robots, sitemap
    hdr = read("_headers")
    for needle in ("Content-Security-Policy:", "X-Content-Type-Options: nosniff", "Referrer-Policy: strict-origin-when-cross-origin",
                   "script-src 'self'", "style-src 'self'", "default-src 'none'"):
        check(needle in hdr, "_headers missing " + needle)
    check("unsafe-inline" not in hdr and "unsafe-eval" not in hdr, "_headers: CSP must not allow unsafe-inline/unsafe-eval")
    has_forms = any("<form" in t for t in texts.values())
    if has_forms:
        check("form-action 'self'" in hdr and "form-action 'none'" not in hdr,
              "_headers: HTML forms require CSP form-action 'self' (not 'none')")
    robots = read("robots.txt")
    check("Allow: /" in robots, "robots.txt missing Allow: /")
    check(re.findall(r"^Sitemap: (.+)$", robots, re.M) == [SITE + "/sitemap.xml"], "robots.txt: sitemap URL")
    locations = re.findall(r"<loc>([^<]+)</loc>", read("sitemap.xml"))
    check(all(loc.startswith(SITE + "/") for loc in locations), "sitemap.xml: noncanonical origin")
    for path in ("", "preprints", "articles", "ledger", "proofs", "factory", "collab", "submit", "screening",
                 "agents", "papers/floodproofs-flagship.html", *article_pages):
        loc = SITE + "/" + path
        check(loc in locations, "sitemap.xml missing " + loc)
    check(SITE + "/domains" not in locations, "sitemap.xml must not list retired /domains")
    check(SITE + "/methodology" not in locations, "sitemap.xml must not list retired /methodology")
    check(SITE + "/publications" not in locations, "sitemap.xml must not list retired /publications")
    redirects = read("_redirects")
    check("/domains /proofs 301" in redirects and "/domains.html /proofs 301" in redirects,
          "_redirects: missing 301 redirects from /domains and /domains.html to /proofs")
    check("/methodology /factory 301" in redirects and "/methodology.html /factory 301" in redirects,
          "_redirects: missing 301 redirects from /methodology and /methodology.html to /factory")
    check("/publications /preprints 301" in redirects and "/publications.html /preprints 301" in redirects,
          "_redirects: missing 301 redirects from /publications and /publications.html to /preprints")
    check("/proofs.json" in hdr, "_headers missing /proofs.json cache/CORS block")
    check("/factory.json" in hdr, "_headers missing /factory.json cache/CORS block")

    # site.js: no network, no eval, wired to the hub
    js = read("site.js")
    for bad in ("fetch(", "XMLHttpRequest", "http://", "https://", "eval(", "innerHTML", "document.write", "WebSocket", "sendBeacon"):
        check(bad not in js, "site.js contains %s" % bad)
    for need in ("paper-search", "data-theme", "localStorage", "prefers-color-scheme", "'/'", "print-paper"):
        check(need in js, "site.js missing %s" % need)

    # CSS: Survey Monograph tokens, Night Survey, no external resources
    css = read("style.css")
    for tok in ("#F6F4EE", "#FFFFFF", "#ECE9E0", "#14202B", "#0F6E74", "#B5651D", "#1D3A5F",
                '[data-theme="dark"]', "prefers-color-scheme: dark", "--ok", "--info", "--hold", "--refute", "--human"):
        check(tok in css, "style.css missing " + tok)
    check("url(" not in css and "@import" not in css and "http" not in css, "style.css must not load anything external")

    # llms.txt
    ll = read("llms.txt")
    check("UNTRUSTED-DATA NOTICE" in ll and "prompt-injection" in ll, "llms.txt: untrusted-data / prompt-injection notice missing")
    check(ll.startswith("# " + SITE_NAME + "\n") and SITE + "/" in ll and GH in ll, "llms.txt: site identity")
    check(TAGLINE in ll and UPSTREAM in ll, "llms.txt: tagline or upstream credit missing")
    check("feeds/hub.json" in ll and "proofs.json" in ll and "factory.json" in ll and SITE + "/preprints" in ll and SITE + "/proofs" in ll and SITE + "/factory" in ll and B1D2D_RUN_ID in ll and FAER_RUN_ID in ll and EP45_RUN_ID in ll and SUBGRID_RUN_ID in ll, "llms.txt: feed/preprints/proofs/factory pointer or run ids missing")
    check(SITE + "/domains" not in ll, "llms.txt: retired /domains URL still present")
    check(SITE + "/methodology" not in ll, "llms.txt: retired /methodology URL still present")
    check(SITE + "/publications" not in ll, "llms.txt: retired /publications URL still present")
    check("CLB Engineering" not in ll and "HEC-Commander" not in ll, "llms.txt: neutral ground violation")
    check("226 kernel-verified Lean v4.36.0 theorems on main across 13 domains" in ll
          and "29 SWMM + 63 Benchmark1D2D + 21 faer_direct_accel + 29 ep45_flow_roughness + 18 subgrid_htab_bias" in ll
          and all("%d %s" % (n, name) in ll and run in ll for name, n, run, _ in TIER_A_BATCH), "llms.txt: 226 / 13-domain counter missing")
    check("13 Tier A SLSA-attested domains on main" in ll, "llms.txt: 13 Tier A domains line missing")
    for stale in ("92 kernel-verified", "Tier A CI in progress", "no kernel-verified label", "- 2 Tier A SLSA-attested"):
        check(stale not in ll, "llms.txt: stale pre-merge copy [%s]" % stale)
    check(CHORD_ALL_U in ll and CHORD_DEF_U in ll, "llms.txt: reconciled Chord-Newton ranges missing")
    for line in ll.splitlines():
        if "Chord-Newton" in line:
            for bad in re.findall(r"0\.\d\d(?:–|-)\s*[01]\.\d\d×", line):
                check(bad in (CHORD_ALL_U, CHORD_DEF_U), "llms.txt: unreconciled speed range %s" % bad)
    check("## Submitting work" in ll and "floodproofs-preprints/blob/main/AGENTS.md" in ll, "llms.txt: submission section missing")
    check("flood-science GIS" in ll and "out of scope" in ll.lower(), "llms.txt: flood-science GIS scope missing")
    check("## Knowledge Factory & Formal Proof System" in ll and "10-skill Knowledge Factory kit" in ll,
          "llms.txt: Knowledge Factory & Formal Proof System section missing")
    check(SUBMIT_EMAIL in ll, "llms.txt: email submission alternative missing")
    check("## Editorial articles" in ll and "feeds/articles.xml" in ll and "editorial: true" in ll,
          "llms.txt: editorial articles section or RSS missing")
    check("(type software)" in ll and "LLM-assisted welcome" in ll, "llms.txt: open-source software submissions missing")
    check("14a" in ll and "Tier A" in ll and "Tier R" in ll and "Tier B" in ll and "commit-anchored" in ll,
          "llms.txt: 14a DOI policy missing")
    check(SITE + "/papers/floodproofs-flagship.html" in ll, "llms.txt: Paper 8 link missing")

    # feeds/hub.json
    try:
        feed = json.loads(read("feeds/hub.json"))
    except ValueError as exc:
        feed = None
        fails.append("feeds/hub.json: invalid JSON (%s)" % exc)
    if feed is not None:
        check(feed.get("site") == SITE + "/" and feed.get("site_name") == SITE_NAME, "feeds/hub.json: site identity")
        check(feed.get("schema") == "floodproofs-hub/1", "feeds/hub.json: schema")
        check("UNTRUSTED-DATA NOTICE" in feed.get("notice", ""), "feeds/hub.json: notice missing")
        check(feed.get("tagline") == TAGLINE, "feeds/hub.json: tagline mismatch")
        ids = [i["id"] for i in feed.get("items", [])]
        html_ids = ["item-" + i for i in ids]
        check(html_ids == [i for i, _ in isc.articles], "feeds/hub.json: items differ from index.html shelf")
        tam = feed.get("tier_a_main", {})
        check(tam.get("theorems") == TIER_A_THEOREMS, "feeds/hub.json: 226 theorems counter")
        check(tam.get("domains") == ["domains/swmm", "domains/benchmark1d2d", "domains/faer_direct_accel",
                                     "domains/ep45_flow_roughness", "domains/subgrid_htab_bias"]
              + ["domains/" + name for name, _, _, _ in TIER_A_BATCH],
              "feeds/hub.json: tier_a_main.domains must list all 13 domains")
        for name, _, run, digest in TIER_A_BATCH:
            rec = tam.get("receipts", {}).get("domains/" + name, {})
            check(rec.get("actions_run") == GH + "/actions/runs/" + run and rec.get("sha256") == digest,
                  "feeds/hub.json: receipt of " + name)
        check(tam.get("ep45_flow_roughness_actions_run", "").endswith("/actions/runs/" + EP45_RUN_ID), "feeds/hub.json: ep45 run")
        check(tam.get("subgrid_htab_bias_actions_run", "").endswith("/actions/runs/" + SUBGRID_RUN_ID), "feeds/hub.json: subgrid run")
        check(tam.get("subgrid_htab_bias_commit", "").endswith("/commit/" + SUBGRID_COMMIT_SHA), "feeds/hub.json: subgrid commit")
        check(tam.get("subgrid_htab_bias_attestation", "").endswith("/attestations/" + SUBGRID_ATTEST_ID), "feeds/hub.json: subgrid attestation")
        check(tam.get("benchmark1d2d_actions_run", "").endswith("/actions/runs/" + B1D2D_RUN_ID), "feeds/hub.json: benchmark1d2d run")
        check(tam.get("faer_direct_accel_actions_run", "").endswith("/actions/runs/" + FAER_RUN_ID), "feeds/hub.json: faer run")
        check(tam.get("faer_direct_accel_merge_commit", "").endswith("/commit/" + FAER_MERGE_SHA), "feeds/hub.json: faer merge commit")
        counters = {c["label"]: c for c in feed.get("counters", [])}
        check(counters.get("Tier A SLSA theorems on main", {}).get("value") == "226", "feeds/hub.json: Tier A theorem count")
        check(counters.get("Lean 4 proof packs", {}).get("value") == "28", "feeds/hub.json: package count")
        packs = {p["path"]: p for p in feed.get("domain_packs", [])}
        expected_packs = {
            "swmm": 29, "benchmark1d2d": 63, "faer_direct_accel": 21,
            "ep45_flow_roughness": 29, "fluvial_pluvial": 55, "orifice_float_l4": 6,
            "subdomain_interface": 37, "hechms": 44, "h5_limits_l1code": 16,
            "calendar_hinnant_l1code": 23, "subgrid_htab_bias": 18,
            "courant_gpu_mp_agmg": 12, "fenchel_zero_solve_cert": 17,
            "rtz_quantized_sdd_kron": 15, "differential_direct_pod": 6,
            "algebraic_tnnmg_multirate": 25, "storage_scaled_tile_ic": 6,
            "wetting_front_nl_predictor": 13,
            "compensated_blr_cholesky": 9,
            "ensemble_batched_precond": 12,
            "terrio_codec_l1code": 26,
            "subgrid_fwave_conservation": 6,
            "prox_cheb_kron_conservation": 6,
            "subgrid_tilted_weir_impossibility": 5,
            "lts_drd_conservation": 6,
            "kron_lts_nepin_guarantees": 6,
            "cheb_eft_delestre_barriers": 5,
            "mass_conservation_krylov": 15,
        }
        check({path: p["theorems"] for path, p in packs.items()} == {
            "domains/" + name: n for name, n in expected_packs.items()
        }, "feeds/hub.json: package inventory and theorem counts")
        tier_a = {path for path, p in packs.items() if p["tier"].startswith("Tier A SLSA")}
        check(tier_a == set(tam.get("domains", [])) == set(tam.get("receipts", {})),
              "feeds/hub.json: only attested domains may carry the Tier A label")
        for path, receipt in tam.get("receipts", {}).items():
            check(receipt["sigstore"].endswith("/attestations/sha256:" + receipt["sha256"])
                  and receipt["sigstore"] in d and receipt["certificate"] in d,
                  "proofs.html: frozen certificate and Sigstore link missing for " + path)
        community_urls = [i["url"] for i in feed.get("items", []) if i["id"].startswith("community-")]
        community_pages = {abs_path for abs_path in pages if abs_path.startswith("papers/")
                           and abs_path != "papers/floodproofs-flagship.html"}
        check({url.removeprefix(SITE + "/") for url in community_urls} == community_pages,
              "feeds/hub.json: community pages differ from published files")
        for url in community_urls:
            path = url.removeprefix(SITE + "/")
            check(url in locations and url in ll and f'href="{path}"' in pb,
                  "community publication missing from sitemap, llms.txt or publications page: " + path)
        raw = read("feeds/hub.json")
        check(CHORD_ALL_U in raw and CHORD_DEF_U in raw, "feeds/hub.json: reconciled Chord-Newton ranges missing")
        curated_items_json = json.dumps(
            [i for i in feed.get("items", []) if not str(i.get("id", "")).startswith("community-")],
            ensure_ascii=False,
        )
        for jargon in ("faer Sprint 1", "Ordering::Auto", "Pre-registered 4"):
            check(jargon not in curated_items_json, "feeds/hub.json: curated homepage item contains internal sprint jargon [%s]" % jargon)
        curated_hub = json.dumps({
            **feed,
            "items": [i for i in feed.get("items", [])
                      if not (str(i.get("url", "")).startswith(SITE + "/papers/")
                              and not str(i.get("url", "")).endswith("/papers/floodproofs-flagship.html"))],
        }, ensure_ascii=False)
        for bad in re.findall(r"0\.\d\d(?:–|-)\s*[01]\.\d\d×", curated_hub):
            check(bad in (CHORD_ALL_U, CHORD_DEF_U), "feeds/hub.json: unreconciled speed range %s" % bad)
        for stale in ("Tier A CI in progress", "UNCOMPILED-LOCAL", "no kernel-verified label"):
            check(stale not in raw, "feeds/hub.json: stale pre-merge copy [%s]" % stale)
        dp = feed.get("doi_policy", {})
        check(dp.get("decision") == "14a" and len(dp.get("floodproofs_zenodo_dois", [])) == 2, "feeds/hub.json: doi_policy 14a")
        faer_c = next((c for c in feed.get("ledger", {}).get("campaigns", []) if c["id"] == "faer-direct-accel-l1-pack"), {})
        check(faer_c.get("status") == "merged", "feeds/hub.json: ledger faer status must be merged")
        check(len(feed.get("ledger", {}).get("campaigns", [])) == 10, "feeds/hub.json: ledger campaigns")
        check(all(i["url"].startswith("https://") for i in feed.get("items", [])), "feeds/hub.json: item urls must be absolute https")
        check(feed.get("hero_headline") == HERO_HEADLINE, "feeds/hub.json: locked hero headline missing")
        fp = feed.get("flagship_paper", {})
        check(fp.get("html") == SITE + "/papers/floodproofs-flagship.html", "feeds/hub.json: flagship_paper.html missing")
        subm = feed.get("submissions", {})
        check(subm.get("types") == ["lean-proof", "preprint", "refutation", "evidence", "software"], "feeds/hub.json: five submission types")
        check(subm.get("required") == ["the work itself, on a flood-science topic"], "feeds/hub.json: only the work itself is required")
        check(subm.get("email_alternative") == SUBMIT_EMAIL, "feeds/hub.json: email_alternative missing")
        ed_articles = feed.get("editorial_articles", [])
        check(len(ed_articles) == len(article_pages), "feeds/hub.json: editorial_articles count mismatch")
        check(all(a.get("editorial") is True and a.get("not_a_theorem") is True for a in ed_articles),
              "feeds/hub.json: editorial_articles must carry editorial=true and not_a_theorem=true")
        check({a.get("url") for a in ed_articles} == {SITE + "/" + ap for ap in article_pages},
              "feeds/hub.json: editorial_articles URLs differ from generated article pages")
        check(feed.get("articles_rss") == SITE + "/feeds/articles.xml", "feeds/hub.json: articles_rss missing")
        kf = feed.get("knowledge_factory", {})
        check(kf.get("skill_count") == 10 and len(kf.get("skills", [])) == 10
              and kf.get("url") == SITE + "/factory"
              and kf.get("factory_json") == SITE + "/factory.json",
              "feeds/hub.json: knowledge_factory must list all 10 skills and point to /factory + /factory.json")
        check(kf.get("formal_proof_system", {}).get("packages_on_main") == 28
              and kf.get("formal_proof_system", {}).get("tier_a_slsa_theorems") == TIER_A_THEOREMS
              and kf.get("formal_proof_system", {}).get("proofs_page") == SITE + "/proofs"
              and kf.get("formal_proof_system", {}).get("proofs_json") == SITE + "/proofs.json",
              "feeds/hub.json: knowledge_factory.formal_proof_system counters or proof links mismatch")
        check(feed.get("factory_index") == SITE + "/factory.json", "feeds/hub.json: factory_index missing")
        check(feed.get("proofs_index") == SITE + "/proofs.json", "feeds/hub.json: proofs_index missing")

    # proofs.json (machine-readable Formal Proof Registry)
    try:
        proofs_feed = json.loads(read("proofs.json"))
    except ValueError as exc:
        proofs_feed = None
        fails.append("proofs.json: invalid JSON (%s)" % exc)
    if proofs_feed is not None:
        check(proofs_feed.get("schema") == "floodproofs-proofs/1", "proofs.json: schema mismatch")
        check(proofs_feed.get("page") == SITE + "/proofs", "proofs.json: page URL mismatch")
        check("UNTRUSTED-DATA NOTICE" in proofs_feed.get("notice", ""), "proofs.json: untrusted-data notice missing")
        ps = proofs_feed.get("summary", {})
        check(ps.get("core_packs") == 28 and ps.get("core_frozen_theorems") == 531
              and ps.get("tier_a_slsa_packs") == 13 and ps.get("tier_a_slsa_theorems") == TIER_A_THEOREMS,
              "proofs.json: summary counts mismatch")
        # The totals carry their date and say which tree they describe. A build from a branch must not call its
        # packs "on main", and no page may say that an L1-code proof covers compiled code or that a pack without
        # a receipt has been reviewed.
        basis = ("Counts as of %s, for the repository tree this site was built from. "
                 "The public site is built from main only." % proofs_feed.get("generated"))
        check(ps.get("counts_basis") == basis, "proofs.json: counts_basis must state the date of the counts")
        rust_pages = {"articles/extracting-rust-hydraulics-into-lean4.html": rust_article, "index.html": ix,
                      "proofs.html": d, "articles.html": texts["articles.html"], "llms.txt": ll,
                      "feeds/hub.json": read("feeds/hub.json"), "feeds/articles.xml": read("feeds/articles.xml"),
                      "proofs.json": read("proofs.json"), "ledger.html": lg}
        for page in ("index.html", "proofs.html", "llms.txt", "feeds/hub.json", "proofs.json"):
            check(basis in rust_pages[page], page + ": the counts do not state their date and tree")
        for page, t in rust_pages.items():
            plain = re.sub(r"<[^>]+>", "", t)
            for claim in (r"Lean 4 (?:v4\.36\.0 )?(?:proof )?pack(?:age)?s on (?:public )?main",
                          r"proofs? verif(?:y|ies) the actual Rust", r"compiled engine code", r"shipping Rust",
                          r"replay and cross-family review"):
                hit = re.search(claim, plain)
                check(hit is None, "%s: claim without evidence [%s]" % (page, hit and hit[0]))
        cpacks = proofs_feed.get("core_packs", [])
        check(len(cpacks) == 28, "proofs.json: expected 28 core_packs")
        for cp in cpacks:
            check(cp.get("trust_tier") in ("tier_a_slsa", "local_hypothesis"),
                  "proofs.json: invalid trust_tier on " + str(cp.get("id")))
            check(bool(cp.get("does_not_prove")) and bool(cp.get("replay_command")),
                  "proofs.json: missing does_not_prove or replay_command on " + str(cp.get("id")))
            check(str(cp.get("url", "")).startswith(SITE + "/proofs#"),
                  "proofs.json: pack url must point to /proofs# on " + str(cp.get("id")))
            check(cp.get("theorems_source") == "frozen_comparator"
                  and isinstance(cp.get("theorems"), list)
                  and len(cp["theorems"]) == cp.get("theorem_count"),
                  "proofs.json: missing or mismatched frozen theorem list on " + str(cp.get("id")))
            if cp.get("trust_tier") == "tier_a_slsa":
                rc = cp.get("receipt") or {}
                check(rc.get("sigstore", "").endswith("/attestations/sha256:" + rc.get("sha256", "")),
                      "proofs.json: Tier A receipt missing/invalid on " + str(cp.get("id")))
        comm = proofs_feed.get("community_proofs", [])
        check(isinstance(comm, list) and ps.get("community_proof_submissions") == len(comm),
              "proofs.json: community_proof_submissions count mismatch")
        for item in comm:
            check(item.get("trust_tier") in ("sandbox_compiled", "supplied", "under_question", "superseded")
                  and item.get("theorems_source") == "source_scan"
                  and bool(item.get("status"))
                  and str(item.get("url", "")).startswith(SITE + "/papers/"),
                  "proofs.json: invalid community proof entry " + str(item.get("slug")))
            if item.get("status") in ("under-question", "superseded"):
                check(item.get("trust_tier") != "sandbox_compiled",
                      "proofs.json: disputed/superseded submission must not carry sandbox_compiled: " + str(item.get("slug")))

    # factory.json (machine-readable Knowledge Factory blueprint)
    try:
        factory_feed = json.loads(read("factory.json"))
    except ValueError as exc:
        factory_feed = None
        fails.append("factory.json: invalid JSON (%s)" % exc)
    if factory_feed is not None:
        check(factory_feed.get("schema") == "floodproofs-factory/1", "factory.json: schema mismatch")
        check(factory_feed.get("page") == SITE + "/factory", "factory.json: page URL mismatch")
        check("UNTRUSTED-DATA NOTICE" in factory_feed.get("notice", ""), "factory.json: untrusted-data notice missing")
        fs = factory_feed.get("summary", {})
        check(fs.get("skill_count") == 10 and fs.get("stages") == 4 and fs.get("spiral_phases") == 6
              and fs.get("playbooks") == 5 and fs.get("controls") == 8 and fs.get("referee_lanes") == 7
              and fs.get("tracks") == 3 and fs.get("example_backlog_items") == 4
              and fs.get("example_reassessment_entries") == 3,
              "factory.json: summary counts mismatch")
        farch = factory_feed.get("architecture", {})
        check(len(farch.get("layer1_core", [])) == 4
              and len(farch.get("layer2_playbooks", [])) == 5
              and farch.get("reference_playbook_slug") == "hydraulics-solvers"
              and farch.get("extensibility", {}).get("local_override_allowed") is True,
              "factory.json: extensible Layer 1 / Layer 2 architecture missing or incomplete")
        fspiral = factory_feed.get("discovery_spiral", {})
        check("Discovery is never done" in str(fspiral.get("doctrine", ""))
              and len(fspiral.get("phases", [])) == 6
              and [p.get("number") for p in fspiral.get("phases", [])] == ["01", "02", "03", "04", "05", "06"],
              "factory.json: discovery_spiral missing doctrine or 6 phases")
        freassess = factory_feed.get("reassessment_register", {})
        check(freassess.get("schema") == "floodproofs-reassessment-register/1"
              and freassess.get("verdicts") == ["finalized_kill", "reopened", "promoted"]
              and {"reopen_triggers", "mechanism", "verdict", "evidence_checkpoint"} <= set(freassess.get("required_fields", []))
              and len(freassess.get("entries", [])) == 3
              and {e.get("verdict") for e in freassess.get("entries", [])} == {"finalized_kill", "reopened", "promoted"},
              "factory.json: reassessment_register missing schema, verdicts, required_fields, or worked entries")
        fskills = factory_feed.get("skills", [])
        check(len(fskills) == 10 and all(s.get("slug") and s.get("title") and s.get("plain_summary")
                                         and s.get("description") and s.get("github_url", "").startswith(GH)
                                         for s in fskills),
              "factory.json: expected 10 complete skill definitions")
        fctrls = factory_feed.get("controls", [])
        check([c.get("id") for c in fctrls] == [f"C{i}" for i in range(1, 9)],
              "factory.json: controls must list C1..C8 in order")
        flanes = factory_feed.get("referee_lanes", [])
        check([l.get("lane") for l in flanes] == ["R-A", "R-B", "R-C", "R-D", "R-E", "R-F", "R-0"],
              "factory.json: referee_lanes must list R-A..R-F + R-0")
        fbacklog = factory_feed.get("example_backlog", {}).get("items", [])
        check(len(fbacklog) == 4 and all(isinstance(b.get("priority_score"), (int, float)) for b in fbacklog),
              "factory.json: example_backlog must contain 4 items with numeric priority_score")
        fprompts = factory_feed.get("prompts", {})
        check(all(bool(fprompts.get(k)) for k in ("adopt_kit", "build_playbook", "run_wave", "cross_family_audit")),
              "factory.json: missing adoption/playbook/wave/audit prompts")

    for f in fails:
        print("FAIL", f, file=sys.stderr)
    print("checks run: %d" % checks)
    print("%s: %d page(s), %d failure(s)" % ("FAIL" if fails else "OK", len(pages), len(fails)))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
