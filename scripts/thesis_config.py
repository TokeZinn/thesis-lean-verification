"""Authoritative source and versioned audit locations. Never writes the thesis."""
from pathlib import Path
import json
import re
import subprocess

from inventory_common import implementation_fingerprint as source_fingerprint

PROJECT_ROOT = Path(__file__).resolve().parents[1]
# Canonical thesis working copy since 2026-10-21 (git clone of TokeZinn/Doctoral-Thesis).
THESIS_ROOT = PROJECT_ROOT.parent / "Doctoral Thesis"
AUDIT_RELATIVE = Path("audit/doctoral-2026-10-20")
# The dated audit directory stays on the author's machine. The few files the
# CI steps read are published as copies here, next to the other bridge data.
REVIEW_RELATIVE = Path("bridge-data/review")
REVIEW_INPUTS = ("snapshot.json", "findings.json", "block-review.json", "archived-intraday.json",
                 "supplementary-lean-modules.json", "legacy-intraday")


def current_audit(root: Path) -> Path:
    dated = root / AUDIT_RELATIVE
    return dated if (dated / "snapshot.json").is_file() else root / "audit/ultravibe"


def review_inputs(root: Path) -> Path:
    """Where the review inputs are read from: the published copies when present, else the audit."""
    published = root / REVIEW_RELATIVE
    return published if (published / "snapshot.json").is_file() else current_audit(root)


def validate_release_metadata(snapshot: dict, metadata: dict) -> None:
    """The public build can verify this part of the release without the private thesis."""
    commit = snapshot.get("sourceCommit", "")
    if not re.fullmatch(r"[0-9a-f]{40}", commit) or metadata.get("sourceCommit") != commit:
        raise ValueError("Thesis metadata and review snapshot must pin the same full Git commit")
    active = metadata["sourceHashes"]
    expected = {"master.tex"} | {row["source"] for row in metadata["sources"]}
    if set(active) != expected or any(snapshot["sourceHashes"].get(p) != h for p, h in active.items()):
        raise ValueError("Active thesis source fingerprints differ from the review snapshot")


def verify_thesis_checkout(root: Path, snapshot: dict) -> str:
    """Only attribute TeX extracts to a commit when their working sources match it."""
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if head != snapshot.get("sourceCommit"):
        raise ValueError(f"Thesis HEAD {head} differs from the reviewed commit")
    files = subprocess.check_output(["git", "ls-tree", "-rz", "--name-only", head], cwd=root)
    paths = {p for p in files.decode("utf-8").split("\0") if p.endswith((".tex", ".sty", ".bib"))}
    if paths != set(snapshot["sourceHashes"]):
        raise ValueError("The reviewed TeX, style and bibliography files differ from the commit")
    dirty = subprocess.run(["git", "diff", "--quiet", head, "--", "*.tex", "*.sty", "*.bib"], cwd=root)
    if dirty.returncode:
        raise ValueError("The thesis working sources differ from the reviewed commit")
    for path in sorted(paths):
        if source_fingerprint(root / path) != snapshot["sourceHashes"][path]:
            raise ValueError(f"Reviewed source fingerprint differs for {path}")
    return head


def stored_path_name(stored: str) -> str:
    """Last component of a path string recorded on any OS.

    Snapshot manifests store the Windows path of the author's checkout; on a
    POSIX CI runner `Path(...).name` would return the whole string, so split on
    both separators explicitly.
    """
    return [part for part in stored.replace("\\", "/").split("/") if part][-1]


def source_name(thesis_root: Path) -> str:
    manifest = thesis_root.parent / "snapshot.json"
    if manifest.is_file():
        capture = json.loads(manifest.read_text(encoding="utf-8"))
        if capture.get("snapshotRoot") and Path(capture["snapshotRoot"]).resolve() == thesis_root.resolve():
            return stored_path_name(capture["sourceRoot"])
    return thesis_root.name
