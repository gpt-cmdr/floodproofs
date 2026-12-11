#!/usr/bin/env python3
"""Watch EPA SWMM, the HydroCouple OpenSWMM engine and Bob Dickinson's SwmmXsect
Lean proofs, and say which SWMM findings still hold on the current engines.

Standard library only (plus git, cmake, ninja and a C/C++ compiler for `build`,
and elan/lake for the Lean re-check in `run`).

  python scripts/swmm_upstream.py check  [--json OUT] [--md OUT]
      ls-remote every tracked ref, list the files that changed since each pin,
      and derive a status for every finding on every ref. Network: git only.

  python scripts/swmm_upstream.py build  --workdir DIR [--refs id,id]
      clone each buildable ref at its current head and build it (Linux/macOS).
      Writes DIR/engines.json.

  python scripts/swmm_upstream.py run    --workdir DIR [--json OUT] [--md OUT]
      run the reproducers, Dickinson's rect-triangular deck, the source checks
      and the Lean re-check of Dickinson's theorems against each engine's
      current xsect.dat. Writes DIR/results.json.

  python scripts/swmm_upstream.py record --results DIR/results.json
      after a human has read the report: move each ref pin to the head that was
      run, and mark findings verified at that head where their check completed.

Statuses are derived here and never stored (agents assert, the builder derives).
"""
from __future__ import annotations

import argparse
import datetime as dt
import fnmatch
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.request

REPO = pathlib.Path(__file__).resolve().parents[1]
PINS = REPO / "watch" / "swmm" / "pins.json"
REPRO_DIR = REPO / "watch" / "swmm" / "reproducers"

CHECKS = {"repro-slot", "repro-orifice", "repro-rt", "repro-initflow", "repro-initstore", "xsect-lean",
          "source-regex", "manual"}

# Status words, in the order the report sorts them.
STALE = "stale"            # head moved and a file this finding depends on changed
UNVERIFIED = "unverified"  # never checked on this ref
CARRIED = "carried"        # head moved, but none of the finding's files changed
CURRENT = "current"        # verified at the current head
STATUS_ORDER = [STALE, UNVERIFIED, CARRIED, CURRENT]


# ---------------------------------------------------------------- pins

def load_pins(path: pathlib.Path = PINS) -> dict:
    pins = json.loads(path.read_text())
    validate_pins(pins)
    return pins


def validate_pins(pins: dict) -> None:
    """Raise ValueError on a malformed pins file."""
    if pins.get("schema") != 1:
        raise ValueError("pins.json: unknown schema")
    ids = set()
    for r in pins["refs"]:
        if r["repo"] not in pins["repos"]:
            raise ValueError(f"ref {r['id']}: unknown repo {r['repo']}")
        if r["id"] in ids:
            raise ValueError(f"duplicate ref id {r['id']}")
        ids.add(r["id"])
        if not re.fullmatch(r"[0-9a-f]{40}", r["sha"]):
            raise ValueError(f"ref {r['id']}: sha must be 40 hex characters")
    fids = set()
    for f in pins["findings"]:
        if f["id"] in fids:
            raise ValueError(f"duplicate finding id {f['id']}")
        fids.add(f["id"])
        if f["check"] not in CHECKS:
            raise ValueError(f"finding {f['id']}: unknown check {f['check']}")
        for ref_id, sha in f.get("verified", {}).items():
            if ref_id not in ids:
                raise ValueError(f"finding {f['id']}: verified on unknown ref {ref_id}")
            if not re.fullmatch(r"[0-9a-f]{40}", sha):
                raise ValueError(f"finding {f['id']}: bad verified sha for {ref_id}")
        for deck in f.get("decks", []):
            if not (REPO / deck).exists():
                raise ValueError(f"finding {f['id']}: missing deck {deck}")
        for repo, spec in f.get("source_regex", {}).items():
            if not spec.get("files") or not spec.get("pattern"):
                raise ValueError(f"finding {f['id']}: source_regex for {repo} needs files and pattern")
            re.compile(spec["pattern"])
        for repo in f.get("paths", {}):
            if repo not in pins["repos"]:
                raise ValueError(f"finding {f['id']}: paths for unknown repo {repo}")
    for issue in pins.get("upstream_issues", []):
        for fid in issue["findings"]:
            if fid not in fids:
                raise ValueError(f"issue {issue['number']}: unknown finding {fid}")


def save_pins(pins: dict, path: pathlib.Path = PINS) -> None:
    validate_pins(pins)
    path.write_text(json.dumps(pins, indent=2) + "\n")


# ---------------------------------------------------------------- git

def git(*args: str, cwd: str | os.PathLike | None = None) -> str:
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True,
                          text=True).stdout


def ls_remote(url: str) -> dict[str, str]:
    """ref -> sha, with annotated tags peeled to their commit."""
    refs: dict[str, str] = {}
    for line in git("ls-remote", url).splitlines():
        sha, ref = line.split("\t")
        if ref.endswith("^{}"):
            refs[ref[:-3]] = sha
        else:
            refs.setdefault(ref, sha)
    return refs


def version_key(tag: str) -> tuple:
    """v6.0.0-alpha.3 < v6.0.0-beta.1 < v6.0.0; v5.2.4 < v5.2.10."""
    m = re.match(r"v?(\d+)\.(\d+)\.(\d+)(?:-([A-Za-z]+)\.?(\d+)?)?", tag)
    if not m:
        return (-1,)
    major, minor, patch, pre, pre_n = m.groups()
    pre_rank = {"alpha": 0, "beta": 1, "rc": 2}.get((pre or "").lower(), 3 if pre is None else -1)
    return (int(major), int(minor), int(patch), pre_rank, int(pre_n or 0))


def resolve_head(ref_entry: dict, remote: dict[str, str]) -> tuple[str, str] | None:
    """(ref, sha) for a tracked ref; the newest matching tag for tag_pattern refs."""
    pattern = ref_entry.get("tag_pattern")
    if pattern:
        tags = [r for r in remote if r.startswith("refs/tags/")
                and re.fullmatch(pattern, r[len("refs/tags/"):])]
        if not tags:
            return None
        best = max(tags, key=lambda r: version_key(r[len("refs/tags/"):]))
        return best, remote[best]
    ref = ref_entry["ref"]
    return (ref, remote[ref]) if ref in remote else None


def changed_files(url: str, old: str, new: str, cache: dict) -> list[str] | None:
    """Files that differ between two commits (tree diff, no history needed).

    None means the old commit could not be fetched (for example after a force push),
    which the caller treats as 'everything may have changed'.
    """
    if old == new:
        return []
    key = (url, old, new)
    if key in cache:
        return cache[key]
    with tempfile.TemporaryDirectory(prefix="swmm-diff-") as tmp:
        git("init", "-q", tmp)
        try:
            git("fetch", "-q", "--depth=1", "--no-tags", url, old, new, cwd=tmp)
            out = git("diff", "--name-only", old, new, cwd=tmp).splitlines()
        except subprocess.CalledProcessError:
            out = None
    cache[key] = out
    return out


def path_matches(path: str, watched: list[str]) -> bool:
    """A watched entry ending in '/' is a directory prefix; otherwise a glob."""
    for w in watched:
        if w.endswith("/") and path.startswith(w):
            return True
        if fnmatch.fnmatchcase(path, w):
            return True
    return False


# ---------------------------------------------------------------- status

def derive_status(finding: dict, ref_entry: dict, head_sha: str,
                  changes_since: dict[str, list[str] | None]) -> tuple[str, list[str]]:
    """Status of one finding on one ref, and the relevant files that changed.

    changes_since maps a verified sha to the files changed between it and head_sha
    (None if that diff could not be computed).
    """
    verified = finding.get("verified", {}).get(ref_entry["id"])
    if verified is None:
        return UNVERIFIED, []
    if verified == head_sha:
        return CURRENT, []
    files = changes_since.get(verified)
    if files is None:
        return STALE, ["(could not diff against the verified commit)"]
    watched = finding.get("paths", {}).get(ref_entry["repo"], [])
    hits = [f for f in files if path_matches(f, watched)]
    return (STALE, hits) if hits else (CARRIED, [])


def applies(finding: dict, ref_entry: dict) -> bool:
    """A finding is tracked on every ref of a repo it names paths for."""
    return ref_entry["repo"] in finding.get("paths", {})


def check(pins: dict, issue_lookup: bool = True) -> dict:
    remotes = {name: ls_remote(repo["url"]) for name, repo in pins["repos"].items()}
    cache: dict = {}
    refs_out = []
    for r in pins["refs"]:
        url = pins["repos"][r["repo"]]["url"]
        head = resolve_head(r, remotes[r["repo"]])
        entry = {"id": r["id"], "repo": r["repo"], "pinned_ref": r.get("ref"),
                 "pinned_sha": r["sha"], "head_ref": None, "head_sha": None,
                 "moved": None, "changed_files": None}
        if head:
            entry["head_ref"], entry["head_sha"] = head
            entry["moved"] = head[1] != r["sha"] or head[0] != r.get("ref")
            if entry["moved"]:
                entry["changed_files"] = changed_files(url, r["sha"], head[1], cache)
        refs_out.append(entry)

    heads = {e["id"]: e["head_sha"] for e in refs_out}
    ref_by_id = {r["id"]: r for r in pins["refs"]}
    findings_out = []
    for f in pins["findings"]:
        per_ref = {}
        for r in pins["refs"]:
            if not applies(f, r) or heads.get(r["id"]) is None:
                continue
            url = pins["repos"][r["repo"]]["url"]
            head = heads[r["id"]]
            verified = f.get("verified", {}).get(r["id"])
            changes = {}
            if verified and verified != head:
                changes[verified] = changed_files(url, verified, head, cache)
            status, files = derive_status(f, ref_by_id[r["id"]], head, changes)
            per_ref[r["id"]] = {"status": status, "files": files}
        findings_out.append({"id": f["id"], "title": f["title"], "check": f["check"],
                             "refs": per_ref})

    issues_out = []
    for issue in pins.get("upstream_issues", []):
        state = github_issue_state(issue["repo"], issue["number"]) if issue_lookup else None
        issues_out.append({**issue, "state": state})

    return {"generated_utc": now(), "refs": refs_out, "findings": findings_out,
            "upstream_issues": issues_out}


def github_issue_state(repo: str, number: int) -> str | None:
    req = urllib.request.Request(f"https://api.github.com/repos/{repo}/issues/{number}",
                                 headers={"Accept": "application/vnd.github+json"})
    token = os.environ.get("GITHUB_TOKEN")
    if token:
        req.add_header("Authorization", f"Bearer {token}")
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            return json.load(resp).get("state")
    except Exception:  # noqa: BLE001 - a lookup failure must not stop the watch
        return None


def now() -> str:
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat()


def check_markdown(report: dict, pins: dict) -> str:
    out = ["# SWMM upstream watch", "", f"Generated {report['generated_utc']}.", "",
           "## Tracked refs", "",
           "| Ref | Pinned | Head | Moved | Files changed |", "|---|---|---|---|---|"]
    for e in report["refs"]:
        pinned = f"`{e['pinned_sha'][:10]}`"
        if e["head_sha"] is None:
            out.append(f"| {e['id']} | {pinned} | missing upstream | ? | |")
            continue
        head = f"`{e['head_sha'][:10]}`"
        if e["head_ref"] != e["pinned_ref"]:
            head += f" ({e['head_ref'].split('/')[-1]})"
        n = "?" if e["changed_files"] is None and e["moved"] else len(e["changed_files"] or [])
        out.append(f"| {e['id']} | {pinned} | {head} | {'yes' if e['moved'] else 'no'} | {n} |")
    out += ["", "## Findings", "",
            "`stale`: a file the finding depends on changed since it was last verified, so re-run it. "
            "`carried`: the head moved but none of its files did. "
            "`unverified`: never checked on that ref. `current`: verified at the head.", ""]
    ref_ids = [r["id"] for r in pins["refs"] if r["repo"] != "dickinson"]
    out.append("| Finding | Check | " + " | ".join(ref_ids) + " |")
    out.append("|---|---|" + "---|" * len(ref_ids))
    for f in report["findings"]:
        cells = []
        for rid in ref_ids:
            s = f["refs"].get(rid)
            cells.append(s["status"] if s else "")
        out.append(f"| **{f['id']}** {f['title']} | {f['check']} | " + " | ".join(cells) + " |")
    stale = [(f["id"], rid, s["files"]) for f in report["findings"]
             for rid, s in f["refs"].items() if s["status"] == STALE]
    if stale:
        out += ["", "### Why stale", ""]
        for fid, rid, files in stale:
            out.append(f"- {fid} on {rid}: " + ", ".join(f"`{x}`" for x in files[:8])
                       + (" ..." if len(files) > 8 else ""))
    dick = [e for e in report["refs"] if e["repo"] == "dickinson"]
    if dick and dick[0]["moved"]:
        out += ["", "Bob Dickinson's SwmmXsect repository has new commits: read them and "
                "update the `xsect-lean` findings and the `dickinson-main` pin."]
    archived = [r for r in pins["repos"].values() if r.get("archived")]
    for r in archived:
        out += ["", f"{r['name']} is archived (read-only since {r['archived']}): its refs cannot "
                "move, and fixes go to the live forks."]
    if report["upstream_issues"]:
        out += ["", "## Upstream issues and pull requests", ""]
        for i in report["upstream_issues"]:
            kind = "pull" if i.get("kind") == "pr" else "issues"
            label = "PR " if kind == "pull" else ""
            out.append(f"- {label}[{i['repo']}#{i['number']}](https://github.com/{i['repo']}/{kind}/"
                       f"{i['number']}) ({', '.join(i['findings'])}): {i['state'] or 'state unknown'}")
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------- build

def build(pins: dict, workdir: pathlib.Path, only: set[str] | None) -> dict:
    workdir.mkdir(parents=True, exist_ok=True)
    remotes = {name: ls_remote(repo["url"]) for name, repo in pins["repos"].items()}
    engines = {}
    built_by_sha: dict[tuple[str, str], dict] = {}
    for r in pins["refs"]:
        if not r.get("build") or (only and r["id"] not in only):
            continue
        head = resolve_head(r, remotes[r["repo"]])
        if not head:
            print(f"[build] {r['id']}: ref missing upstream, skipped", file=sys.stderr)
            continue
        ref, sha = head
        key = (r["repo"], sha)
        if key in built_by_sha:       # two refs at one commit: build once
            engines[r["id"]] = {**built_by_sha[key], "ref": ref}
            continue
        src = workdir / f"src-{r['repo']}-{sha[:12]}"
        if not (src / ".git").exists():
            git("init", "-q", str(src))
            git("fetch", "-q", "--depth=1", pins["repos"][r["repo"]]["url"], sha, cwd=src)
            git("checkout", "-q", "FETCH_HEAD", cwd=src)
        bins = BUILDERS[r["build"]](src)
        info = {"repo": r["repo"], "ref": ref, "sha": sha, "src": str(src), "binaries": bins}
        built_by_sha[key] = info
        engines[r["id"]] = info
        print(f"[build] {r['id']} @ {sha[:10]}: {', '.join(bins)}", file=sys.stderr)
    path = workdir / "engines.json"
    if only and path.exists():   # a partial build updates the earlier full one
        merged = json.loads(path.read_text())
        merged.update(engines)
        engines = merged
    path.write_text(json.dumps(engines, indent=2) + "\n")
    return engines


def _cmake(src: pathlib.Path, flags: list[str]) -> pathlib.Path:
    bdir = src / "build-watch"
    subprocess.run(["cmake", "-S", str(src), "-B", str(bdir), "-G", "Ninja",
                    "-DCMAKE_BUILD_TYPE=Release", *flags], check=True,
                   stdout=subprocess.DEVNULL)
    subprocess.run(["cmake", "--build", str(bdir), "-j", str(os.cpu_count() or 2)],
                   check=True, stdout=subprocess.DEVNULL)
    return bdir


def _find_exe(bdir: pathlib.Path, name: str) -> str:
    hits = sorted(p for p in bdir.rglob(name) if p.is_file() and os.access(p, os.X_OK))
    if not hits:
        raise FileNotFoundError(f"{name} not found under {bdir}")
    return str(hits[0])


def build_epa(src: pathlib.Path) -> dict:
    # EPA swmm_open() passes a MAXFNAME+1 buffer to realpath() (finding OS-B1); glibc's
    # _FORTIFY_SOURCE aborts that call on every run, so it is switched off here.
    bdir = _cmake(src, ["-DCMAKE_C_FLAGS=-U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=0"])
    return {"legacy": _find_exe(bdir, "runswmm")}


def build_openswmm(src: pathlib.Path) -> dict:
    # FAST_* OFF is HydroCouple's shipping, bit-exact preset; 2D, HDF5, GeoPackage and GPU are not needed.
    bdir = _cmake(src, ["-DOPENSWMM_BUILD_2D=OFF", "-DOPENSWMM_WITH_HDF5=OFF",
                        "-DOPENSWMM_WITH_GEOPACKAGE=OFF", "-DOPENSWMM_BUILD_GPU_PLUGIN=OFF",
                        "-DOPENSWMM_FAST_XSECT_LOOKUP=OFF", "-DOPENSWMM_FAST_MANNING_POW=OFF"])
    return {"v6": _find_exe(bdir, "openswmm"), "legacy": _find_exe(bdir, "openswmm-legacy")}


BUILDERS = {"epa": build_epa, "openswmm": build_openswmm}


# ---------------------------------------------------------------- run

ROW = re.compile(r"^\s*([\d.]+)\s+([\d.]+)\s+(\d+)\s+\|\s+(-?[\d.]+|nan)\s+([\d.]+|nan)\s+"
                 r"([\d.]+|nan)\s+([\d.]+|nan)\s+([\d.]+|nan)\s+([\d.]+|nan)\s*$")


def parse_reproducer_output(text: str) -> dict:
    """{label: {"slot": [rows], "orifice_nonmonotone": bool|None}} from verify_reproducers.py."""
    out: dict[str, dict] = {}
    label = deck = None
    for line in text.splitlines():
        m = re.match(r"^=== (.+?) :: (\S+)$", line)
        if m:
            label, deck = m.groups()
            out.setdefault(label, {"slot": [], "orifice_nonmonotone": None})
            if deck.startswith("side_orifice"):
                out[label]["orifice_nonmonotone"] = False
            continue
        if label is None:
            continue
        if deck.startswith("slot"):
            m = ROW.match(line)
            if m:
                v = [float(x) for x in m.groups()]
                out[label]["slot"].append({"dt": v[0], "var": v[1], "trials": int(v[2]),
                                           "cont": v[3], "dt_min": v[4], "dt_avg": v[5],
                                           "dt_max": v[6], "iters": v[7], "nonconv": v[8]})
        elif line.strip().startswith("NON-MONOTONE"):
            out[label]["orifice_nonmonotone"] = True
    return out


def classify_slot(rows: list[dict]) -> dict:
    """Defect present/absent for OS-F1..F3 from the SLOT deck sweep."""
    def row(dt_, var, trials):
        for r in rows:
            if r["dt"] == dt_ and r["var"] == var and r["trials"] == trials:
                return r
        return None
    fixed8 = sorted((r for r in rows if r["var"] == 0 and r["trials"] == 8), key=lambda r: r["dt"])
    onset = next((r["dt"] for r in fixed8 if r["nonconv"] > 50), None)
    var_rows = [r for r in rows if r["var"] > 0]
    # OS-F3: same fixed step, 8 trials vs 200; the largest step the deck runs both ways.
    both = sorted({r["dt"] for r in rows if r["var"] == 0 and r["trials"] == 8}
                  & {r["dt"] for r in rows if r["var"] == 0 and r["trials"] == 200})
    f3_dt = both[-1] if both else None
    r8, r200 = (row(f3_dt, 0, 8), row(f3_dt, 0, 200)) if both else (None, None)
    return {
        "OS-F1": {"present": onset is not None, "detail": f"non-convergence onset at fixed dt = {onset} s"
                  if onset is not None else "no fixed step up to 60 s failed to converge"},
        "OS-F2": {"present": any(r["nonconv"] > 50 for r in var_rows),
                  "detail": "variable step: " + ", ".join(
                      f"dt<={r['dt']:g} trials {r['trials']}: {r['nonconv']:.1f}% not converging"
                      for r in var_rows)},
        "OS-F3": {"present": bool(r8 and r200 and abs(r8["cont"] - r200["cont"]) > 1.0),
                  "detail": f"continuity at dt {f3_dt:g} s: {r8['cont']:+.3f}% with 8 trials, "
                            f"{r200['cont']:+.3f}% with 200" if r8 and r200 else "rows missing"},
    }


def run_reproducers(engines: dict, workdir: pathlib.Path) -> dict:
    args = []
    for ref_id, info in engines.items():
        for kind, exe in info["binaries"].items():
            args.append(f"{ref_id}:{kind}={exe}")
    proc = subprocess.run([sys.executable, "-I", str(REPRO_DIR / "verify_reproducers.py"),
                           "--workdir", str(workdir), *args],
                          capture_output=True, text=True, timeout=3600)
    (workdir / "reproducers.txt").write_text(proc.stdout + proc.stderr)
    if proc.returncode != 0:
        raise RuntimeError("verify_reproducers.py failed; see reproducers.txt")
    return parse_reproducer_output(proc.stdout)


def fetch_dickinson(pins: dict, workdir: pathlib.Path) -> pathlib.Path:
    ref = next(r for r in pins["refs"] if r["repo"] == "dickinson")
    dest = workdir / f"dickinson-{ref['sha'][:12]}"
    if not (dest / ".git").exists():
        git("init", "-q", str(dest))
        git("fetch", "-q", "--depth=1", pins["repos"]["dickinson"]["url"], ref["sha"], cwd=dest)
        git("checkout", "-q", "FETCH_HEAD", cwd=dest)
    return dest


def run_rt_deck(exe: str, deck: pathlib.Path, workdir: pathlib.Path) -> dict:
    """DX-2: does the engine accept a 1.5 ft triangle in a 1 ft section, and with what Full Area?"""
    with tempfile.TemporaryDirectory(dir=workdir) as tmp:
        shutil.copy(deck, pathlib.Path(tmp) / "m.inp")
        subprocess.run([exe, "m.inp", "m.rpt", "m.out"], cwd=tmp, capture_output=True,
                       timeout=600, check=False)
        rpt = (pathlib.Path(tmp) / "m.rpt").read_text(errors="replace")
    if re.search(r"ERROR\s+\d+", rpt):
        return {"present": False, "detail": "engine rejects the section: "
                + re.search(r"ERROR\s+\d+[^\n]*", rpt).group(0).strip()}
    m = re.search(r"^\s*C1\s+RECT_TRIANG\w*\s+([\d.]+)\s+([\d.]+)", rpt, re.M)
    if not m:
        return {"present": None, "detail": "Full Area not found in the report"}
    full_area = float(m.group(2))
    # For this deck the engine's own getAofY(yFull) is 0.667 ft2; the defective aFull
    # formula wMax * (yFull - yBot/2) gives 0.50 (Dickinson, finding 2).
    return {"present": full_area < 0.6, "detail": f"accepted; Full Area {full_area:.2f} ft2 "
            "(0.67 ft2 is the area the engine computes at full depth)"}


def strip_c_comments(text: str) -> str:
    """Blank out C/C++ comments, keeping line numbers and string literals."""
    out, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if c in "\"'":
            j = i + 1
            while j < n and text[j] != c and text[j] != "\n":
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        elif text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            out.append("".join(ch if ch == "\n" else " " for ch in text[i:j]))
            i = j
        else:
            out.append(c)
            i += 1
    return "".join(out)


def source_regex(src: pathlib.Path, spec: dict) -> dict:
    """Defect present if the pattern occurs in any of the listed files (with line numbers)."""
    hits, seen = [], 0
    for rel in spec["files"]:
        path = src / rel
        if not path.exists():
            continue
        seen += 1
        code = strip_c_comments(path.read_text(errors="replace"))
        for i, line in enumerate(code.splitlines(), 1):
            if re.search(spec["pattern"], line):
                hits.append(f"{rel}:{i}")
    if not seen:
        return {"present": None, "detail": "none of " + ", ".join(spec["files"]) + " found"}
    return {"present": bool(hits), "detail": "pattern found at " + ", ".join(hits) if hits
            else "pattern absent from " + ", ".join(spec["files"])}


def _routing_continuity(rpt: str) -> float | None:
    tail = rpt[rpt.find("Flow Routing Continuity"):] if "Flow Routing Continuity" in rpt else ""
    m = re.search(r"Continuity Error \(%\)[\s.]*:?\s*(-?[\d.]+)", tail)
    return float(m.group(1)) if m else None


def run_initflow(exe: str, decks: list[pathlib.Path], workdir: pathlib.Path) -> dict:
    """OS-F7: the same surcharged chain with conduit InitFlow 0 and 0.02 m3/s.

    The defect is present when a non-zero initial flow alone moves the routing
    continuity error by more than 10 points (2026-12-08: -1.17 % vs -59.65 %).
    """
    conts, ledgers = [], []
    for deck in decks:
        with tempfile.TemporaryDirectory(dir=workdir) as tmp:
            shutil.copy(deck, pathlib.Path(tmp) / "m.inp")
            subprocess.run([exe, "m.inp", "m.rpt", "m.out"], cwd=tmp, capture_output=True,
                           timeout=1200, check=False)
            rpt = (pathlib.Path(tmp) / "m.rpt").read_text(errors="replace")
            conts.append(_routing_continuity(rpt))
            ledgers.append(routing_ledger(rpt))
    out = {"flow": {"present": None, "detail": "continuity error not found in a report"},
           "store": initstore_verdict(ledgers[0]) if ledgers else
           {"present": None, "detail": "no report"}}
    if None not in conts:
        c0, c1 = conts
        out["flow"] = {"present": abs(c1 - c0) > 10.0, "values": conts,
                       "detail": f"routing continuity {c0:+.3f}% with InitFlow 0, "
                                 f"{c1:+.3f}% with InitFlow 0.02 m3/s"}
    return out


def routing_ledger(rpt: str) -> dict:
    """Volumes (second column, 10^6 ltr or 10^6 gal) from the Flow Routing Continuity block."""
    if "Flow Routing Continuity" not in rpt:
        return {}
    block = rpt[rpt.find("Flow Routing Continuity"):]
    block = block[:block.find("Continuity Error")]
    vals = {}
    for name, key in (("External Inflow", "ext_in"), ("External Outflow", "ext_out"),
                      ("Initial Stored Volume", "init"), ("Final Stored Volume", "final"),
                      ("Flooding Loss", "flood")):
        m = re.search(re.escape(name) + r"[\s.]*(-?[\d.]+)\s+(-?[\d.]+)", block)
        if m:
            vals[key] = float(m.group(2))
    return vals


def initstore_verdict(v: dict) -> dict:
    """OS-F7b: in a steady, fully surcharged chain (inflow = outflow, heads held), stored
    volume should not change. The t=0 ledger books only the full-pipe volume, so the slot
    water appears as a gain at the end and as a negative continuity error."""
    need = ("ext_in", "ext_out", "init", "final")
    if not all(k in v for k in need):
        return {"present": None, "detail": "routing ledger not found"}
    gain = v["final"] - v["init"]
    balanced = abs(v["ext_in"] - v["ext_out"]) <= 0.002 * max(v["ext_in"], 1e-9) + 0.0005
    present = balanced and gain > 0.002 * v["init"]
    return {"present": present, "gain": gain, "detail":
            f"initial stored {v['init']:.3f}, final {v['final']:.3f} (+{gain:.3f}) with inflow "
            f"{v['ext_in']:.3f} = outflow {v['ext_out']:.3f} (report volume units)"}


def run_xsect_probe(probe_c: pathlib.Path, src: pathlib.Path, c_dir: str,
                    workdir: pathlib.Path, label: str) -> dict:
    """Compile Dickinson's engine/probe.c against an engine's own C sources and run it.

    Gives the compiled engine's answer for DX-1 (egg section factor jump near empty)
    and DX-2 (rect-triangular aFull vs getAofY(yFull)).
    """
    cdir = src / c_dir
    inc = {str(p.parent) for base in (cdir, src / "include", src / "build-watch")
           if base.exists() for p in base.rglob("*.h")}
    exe = workdir / f"probe-{label}"
    cc = shutil.which("gcc") or shutil.which("cc")
    # OWA keeps shared helpers in src/shared/ and includes them as "shared/x.h".
    shared_dir = cdir.parent / "shared"
    c_files = sorted(cdir.glob("*.c")) + (sorted(shared_dir.glob("*.c")) if shared_dir.is_dir() else [])
    proc = subprocess.run([cc, "-O2", "-D_FORTIFY_SOURCE=0", "-fopenmp", f"-I{cdir}", f"-I{cdir.parent}",
                           *(f"-I{d}" for d in sorted(inc)), "-o", str(exe), str(probe_c),
                           *map(str, c_files), "-lm"],
                          capture_output=True, text=True, timeout=1200)
    if proc.returncode != 0:
        return {"ok": False, "error": "probe did not compile: " + proc.stderr[-600:]}
    out = subprocess.run([str(exe)], capture_output=True, text=True, timeout=120).stdout
    return {"ok": True, **parse_probe(out), "output": out}


def parse_probe(out: str) -> dict:
    pts = [(float(a), float(b)) for a, b in
           re.findall(r"A/Afull\s+([\d.eE+-]+)\s+S/Sfull\s+([\d.eE+-]+)", out)]
    drops = [(a0, s0, a1, s1) for (a0, s0), (a1, s1) in zip(pts, pts[1:]) if s1 < s0]
    m = re.search(r"rect_triang ok=(\d) aFull ([\d.]+)\s+getAofY\(yFull\) ([\d.]+)", out)
    res = {}
    if pts:
        res["DX-1"] = {"present": bool(drops), "detail": (
            "compiled getSofA falls from {:.3g} to {:.3g} between A/Afull {:.10g} and {:.10g}"
            .format(drops[0][1], drops[0][3], drops[0][0], drops[0][2]) if drops else
            f"compiled getSofA increases over all {len(pts)} probe points")}
    if m:
        ok, a_full, a_y = int(m.group(1)), float(m.group(2)), float(m.group(3))
        res["DX-2"] = {"present": bool(ok) and a_full < a_y - 1e-6, "detail":
                       f"setParams {'accepts' if ok else 'rejects'} the section; aFull {a_full:.4f}, "
                       f"getAofY(yFull) {a_y:.4f}"}
    return res


THEOREM = re.compile(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z_][\w.']*)", re.M)
# Lake prints "error: FILE:L:C: msg"; plain lean prints "FILE:L:C: error: msg".
LEAN_ERR = re.compile(r"^(?:error: (?P<f1>[^:\n]+\.lean):(?P<l1>\d+):(?P<c1>\d+):"
                      r"|(?P<f2>[^:\n]+\.lean):(?P<l2>\d+):(?P<c2>\d+): error)", re.M)


def xsect_lean_recheck(dick: pathlib.Path, xsect_dat: pathlib.Path, workdir: pathlib.Path,
                       label: str, max_rounds: int = 40) -> dict:
    """Re-check Dickinson's 78 theorems with the tables of another engine's xsect.dat.

    Runs his parse.py and gen_tables.py on a scratch copy, then builds. Every proof
    that no longer checks is replaced by `sorry` in the scratch copy, round by round,
    until the library builds; `#print axioms` then names every theorem that failed or
    depends on one that failed (sorryAx). Nothing is written to his repository.
    """
    lake = shutil.which("lake") or str(pathlib.Path.home() / ".elan" / "bin" / "lake")
    if not pathlib.Path(lake).exists() and not shutil.which("lake"):
        return {"ok": False, "error": "lake not installed"}
    root = workdir / f"xsect-{label}"
    if root.exists():
        shutil.rmtree(root)
    root.mkdir(parents=True)
    proj = root / "SwmmXsect"
    shutil.copytree(dick, proj, ignore=shutil.ignore_patterns(".git", ".lake"))
    # gen_tables.py writes SwmmXsect/SwmmXsect/Tables.lean relative to its cwd.
    subprocess.run([sys.executable, "-I", str(proj / "parse.py"), str(xsect_dat)], cwd=root,
                   check=True, capture_output=True)
    subprocess.run([sys.executable, "-I", str(proj / "gen_tables.py")], cwd=root, check=True,
                   capture_output=True)
    same_tables = (proj / "SwmmXsect" / "Tables.lean").read_text() == \
        (dick / "SwmmXsect" / "Tables.lean").read_text()

    names: list[str] = []
    for f in sorted((proj / "SwmmXsect").glob("*.lean")):
        names += THEOREM.findall(f.read_text())

    patched: list[str] = []
    for _ in range(max_rounds):
        proc = subprocess.run([lake, "build"], cwd=proj, capture_output=True, text=True,
                              timeout=3600)
        if proc.returncode == 0:
            break
        errs = [(m["f1"] or m["f2"], int(m["l1"] or m["l2"]), int(m["c1"] or m["c2"]))
                for m in LEAN_ERR.finditer(proc.stdout + proc.stderr)]
        if not errs:
            return {"ok": False, "error": "lake build failed without a located error",
                    "log": (proc.stdout + proc.stderr)[-2000:]}
        progress = False
        by_file: dict[str, list[tuple[int, int]]] = {}
        for file, line, col in errs:
            by_file.setdefault(file, []).append((line, col))
        for file, locs in by_file.items():
            path = (proj / file) if not os.path.isabs(file) else pathlib.Path(file)
            lines = path.read_text().splitlines()
            for line, col in sorted(set(locs), reverse=True):
                text = lines[line - 1]
                if text[col:].lstrip().startswith("sorry"):
                    continue
                lines[line - 1] = text[:col] + "sorry"
                patched.append(f"{path.name}:{line}")
                progress = True
            path.write_text("\n".join(lines) + "\n")
        if not progress:
            return {"ok": False, "error": "could not isolate failing proofs",
                    "log": (proc.stdout + proc.stderr)[-2000:]}
    else:
        return {"ok": False, "error": "too many rounds"}

    probe = proj / "WatchAxioms.lean"
    probe.write_text("import SwmmXsect\nopen SwmmXsect\n"
                     + "".join(f"#print axioms {n}\n" for n in names))
    proc = subprocess.run([lake, "env", "lean", probe.name], cwd=proj, capture_output=True,
                          text=True, timeout=3600)
    failing = sorted(set(re.findall(r"'(?:SwmmXsect\.)?([\w.']+)' depends on axioms: \[[^\]]*sorryAx",
                                    proc.stdout)))
    return {"ok": True, "same_tables_as_dickinson": same_tables, "theorems": len(names),
            "failing": failing, "patched_proofs": patched}


def run(pins: dict, workdir: pathlib.Path) -> dict:
    engines = json.loads((workdir / "engines.json").read_text())
    findings = {f["id"]: f for f in pins["findings"]}
    results: dict = {"generated_utc": now(), "engines": engines, "checks": {}}

    repro = run_reproducers(engines, workdir)
    dick = fetch_dickinson(pins, workdir)
    xsect_done: dict[tuple[str, str], dict] = {}

    for ref_id, info in engines.items():
        per = {}
        for kind in info["binaries"]:
            label = f"{ref_id}:{kind}"
            got = repro.get(label, {})
            slot = classify_slot(got.get("slot", [])) if got.get("slot") else {}
            orif = got.get("orifice_nonmonotone")
            per[kind] = {
                **slot,
                "OS-F5": {"present": orif, "detail": "head up, flow down" if orif else
                          ("monotone" if orif is False else "not run")},
                "DX-2": run_rt_deck(info["binaries"][kind], dick / "engine" / "rt_1.5.inp", workdir),
            }
        src = pathlib.Path(info["src"])
        shared = {}
        initflow_cache: dict = {}
        for fid, f in findings.items():
            if f["check"] == "source-regex" and info["repo"] in f.get("source_regex", {}):
                shared[fid] = source_regex(src, f["source_regex"][info["repo"]])
        for fid, f in findings.items():
            if f["check"] in ("repro-initflow", "repro-initstore"):
                decks = [REPO / d for d in f["decks"]]
                for kind, exe in info["binaries"].items():
                    key = (kind, tuple(f["decks"]))
                    if key not in initflow_cache:
                        initflow_cache[key] = run_initflow(exe, decks, workdir)
                    r = initflow_cache[key]
                    per[kind][fid] = r["flow"] if f["check"] == "repro-initflow" else r["store"]
        c_dir = pins.get("c_sources", {}).get(info["repo"])
        if c_dir and (dick / "engine" / "probe.c").exists():
            pr = run_xsect_probe(dick / "engine" / "probe.c", src, c_dir, workdir,
                                 f"{info['repo']}-{info['sha'][:10]}")
            if pr.get("ok"):
                for fid in ("DX-1", "DX-2"):
                    if fid in pr:
                        shared[f"{fid} probe"] = pr[fid]
            else:
                shared["probe"] = {"present": None, "detail": pr["error"]}
        dat_rel = pins.get("xsect_sources", {}).get(info["repo"])
        if dat_rel:
            key = (info["repo"], info["sha"])
            if key not in xsect_done:
                xsect_done[key] = xsect_lean_recheck(dick, src / dat_rel, workdir,
                                                     f"{info['repo']}-{info['sha'][:10]}")
            xr = xsect_done[key]
            shared["xsect-lean"] = xr
            for fid, f in findings.items():
                if f["check"] == "xsect-lean" and xr.get("ok"):
                    broken = [t for t in f.get("theorems", []) if t in xr["failing"]]
                    shared[fid] = {"present": not broken,
                                   "detail": "all of Dickinson's theorems for this finding check "
                                   "against this engine's tables" if not broken else
                                   "no longer checks: " + ", ".join(broken)}
        results["checks"][ref_id] = {"sha": info["sha"], "ref": info["ref"],
                                     "by_binary": per, "source": shared}
    (workdir / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    return results


def run_markdown(results: dict, pins: dict) -> str:
    titles = {f["id"]: f["title"] for f in pins["findings"]}
    out = ["# SWMM findings on the current engines", "", f"Generated {results['generated_utc']}.",
           "", "`present`: the defect still shows. `absent`: it does not (fixed, or the check no "
           "longer applies). Engine checks are runs of compiled code; the `xsect-lean` rows are "
           "Bob Dickinson's Lean 4 theorems re-checked by the Lean kernel against each engine's "
           "own `xsect.dat`.", ""]
    cols = []
    for ref_id, c in results["checks"].items():
        for kind in c["by_binary"]:
            cols.append((ref_id, kind))
    out.append("| Finding | " + " | ".join(f"{r} `{c['sha'][:8]}` {k}" for r, k in cols
                                            for c in [results['checks'][r]]) + " |")
    out.append("|---|" + "---|" * len(cols))
    order = [f["id"] for f in pins["findings"]]

    def sort_key(x):
        base = x.split(" ")[0]
        return (order.index(base) if base in order else 99, x)
    fids = sorted({fid for c in results["checks"].values() for b in c["by_binary"].values() for fid in b}
                  | {fid for c in results["checks"].values() for fid in c["source"]
                     if fid not in ("xsect-lean", "probe")}, key=sort_key)
    for fid in list(fids):
        if fid.endswith(" probe"):
            titles.setdefault(fid, "compiled-engine probe (Dickinson's engine/probe.c, legacy C sources)")
    word = {True: "present", False: "absent", None: "n/a"}
    for fid in fids:
        cells = []
        for ref_id, kind in cols:
            c = results["checks"][ref_id]
            v = c["by_binary"][kind].get(fid) or c["source"].get(fid)
            cells.append(word[v["present"]] if v else "")
        out.append(f"| **{fid}** {titles.get(fid, '')} | " + " | ".join(cells) + " |")
    out += ["", "## Details", ""]
    for ref_id, c in results["checks"].items():
        out.append(f"### {ref_id} @ `{c['sha'][:10]}` ({c['ref']})")
        xr = c["source"].get("xsect-lean")
        if xr:
            if xr.get("ok"):
                same = "identical to" if xr["same_tables_as_dickinson"] else "different from"
                out.append(f"- Lean re-check: tables {same} the ones Dickinson proved against; "
                           f"{xr['theorems'] - len(xr['failing'])}/{xr['theorems']} theorems check"
                           + (": failing " + ", ".join(f"`{t}`" for t in xr["failing"])
                              if xr["failing"] else "."))
            else:
                out.append(f"- Lean re-check did not complete: {xr.get('error')}")
        for kind, b in c["by_binary"].items():
            for fid, v in b.items():
                out.append(f"- {kind} {fid}: {v['detail']}")
        for fid, v in c["source"].items():
            if fid != "xsect-lean":
                out.append(f"- {fid}: {v['detail']}")
        out.append("")
    return "\n".join(out)


# ---------------------------------------------------------------- record

def record(pins: dict, results: dict) -> list[str]:
    """Move pins to the heads that were run and mark completed checks verified there."""
    changes = []
    by_id = {r["id"]: r for r in pins["refs"]}
    for ref_id, c in results["checks"].items():
        r = by_id.get(ref_id)
        if not r:
            continue
        if r["sha"] != c["sha"] or r.get("ref") != c["ref"]:
            changes.append(f"{ref_id}: {r['sha'][:10]} -> {c['sha'][:10]}")
            r["sha"], r["ref"] = c["sha"], c["ref"]
        done = set()
        for b in c["by_binary"].values():
            done |= {fid for fid, v in b.items() if v.get("present") is not None}
        done |= {fid for fid, v in c["source"].items()
                 if fid != "xsect-lean" and v.get("present") is not None}
        for f in pins["findings"]:
            if f["id"] in done and r["repo"] in f.get("paths", {}):
                if f.setdefault("verified", {}).get(ref_id) != c["sha"]:
                    f["verified"][ref_id] = c["sha"]
                    changes.append(f"{f['id']} verified on {ref_id} @ {c['sha'][:10]}")
    return changes


# ---------------------------------------------------------------- main

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("check")
    p.add_argument("--json")
    p.add_argument("--md")
    p.add_argument("--no-issues", action="store_true")
    p = sub.add_parser("build")
    p.add_argument("--workdir", required=True)
    p.add_argument("--refs", help="comma-separated ref ids (default: every buildable ref)")
    p = sub.add_parser("run")
    p.add_argument("--workdir", required=True)
    p.add_argument("--json")
    p.add_argument("--md")
    p = sub.add_parser("record")
    p.add_argument("--results", required=True)
    args = ap.parse_args(argv)

    pins = load_pins()
    if args.cmd == "check":
        report = check(pins, issue_lookup=not args.no_issues)
        md = check_markdown(report, pins)
        if args.json:
            pathlib.Path(args.json).write_text(json.dumps(report, indent=2) + "\n")
        if args.md:
            pathlib.Path(args.md).write_text(md)
        print(md)
    elif args.cmd == "build":
        only = set(args.refs.split(",")) if args.refs else None
        build(pins, pathlib.Path(args.workdir).resolve(), only)
    elif args.cmd == "run":
        results = run(pins, pathlib.Path(args.workdir).resolve())
        md = run_markdown(results, pins)
        if args.json:
            pathlib.Path(args.json).write_text(json.dumps(results, indent=2) + "\n")
        if args.md:
            pathlib.Path(args.md).write_text(md)
        print(md)
    elif args.cmd == "record":
        changes = record(pins, json.loads(pathlib.Path(args.results).read_text()))
        save_pins(pins)
        print("\n".join(changes) if changes else "no changes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
