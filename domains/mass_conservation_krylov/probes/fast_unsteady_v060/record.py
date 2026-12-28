"""Writes the evidence folder: `python record.py <PROBE_PROGRAM> <PROBE_OUT_DIR> <RELEASE_ZIP>
<RELEASED_PROGRAM> <EVIDENCE_DIR>`, after `analyze.py` and `run_release.py` wrote their receipts there.

Records what was run by SHA-256, and the SHA-256 of every raw record, which `RAW_SHA256SUMS.txt`
lets a rerun check: the records are the same bytes on every run of one build. The balance files of
the released program's default solver are copied beside the receipts.
"""

import hashlib
import json
import platform
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCES = ["Cargo.toml", "Cargo.lock", "build.rs", "analyze.py", "run_release.py", "record.py",
           "src/main.rs", "src/json.rs", "src/trace.rs", "src/systems.rs", "src/tables.rs"]


def sha256(path):
    data = Path(path).read_bytes()
    # Text as Git stores it, so the numbers do not depend on the checkout's line ends.
    return hashlib.sha256(data.replace(b"\r\n", b"\n") if path.suffix in
                          (".rs", ".py", ".toml", ".lock") else data).hexdigest()


def main():
    probe, out, archive, program, evidence = map(Path, sys.argv[1:])
    newest = max((HERE / s).stat().st_mtime for s in SOURCES if not s.endswith(".py"))
    assert probe.stat().st_mtime > newest, "the probe program is older than its source"
    raw = sorted(p for p in out.rglob("*") if p.is_file())
    lines = [f"{sha256(p)} *{p.relative_to(out).as_posix()}" for p in raw]
    (evidence / "RAW_SHA256SUMS.txt").write_text("\n".join(lines) + "\n", newline="\n")
    (evidence / "release_runs").mkdir(exist_ok=True)
    for p in sorted((out / "release_runs").glob("*_mkl.csv")):
        (evidence / "release_runs" / p.name).write_bytes(p.read_bytes())
    provenance = {
        "engine": {
            "repository": "https://github.com/gpt-cmdr/ras-commander-fast-unsteady",
            "tag": "v0.6.0", "commit": "137af53e720ffa07bf11a5ff37ed805b07d23d46",
            "release": "https://github.com/gpt-cmdr/ras-commander-fast-unsteady/releases/tag/v0.6.0",
            "release_asset": archive.name, "release_asset_sha256": sha256(archive),
            "released_program_sha256": sha256(program),
        },
        "probe": {
            "links": "the engine's crates, built from source at that commit",
            "rustc": subprocess.run(["rustc", "--version"], capture_output=True, text=True,
                                    check=True).stdout.strip(),
            "profile": "release", "platform": f"{platform.system()} {platform.machine()}",
            "program_sha256": sha256(probe),
            "sources_sha256": {s: sha256(HERE / s) for s in SOURCES},
        },
        "receipts_sha256": {n: sha256(evidence / n) for n in
                            ("analysis.json", "release.json", "RAW_SHA256SUMS.txt")},
    }
    (evidence / "provenance.json").write_text(json.dumps(provenance, indent=1) + "\n", newline="\n")


if __name__ == "__main__":
    main()
