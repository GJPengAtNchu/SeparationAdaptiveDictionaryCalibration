"""Create or verify the file inventory for a reviewed release."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "MANIFEST.sha256"
LOCAL = {
    ".git", ".lake", ".venv", "venv", "generated", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", "build", "dist", ".idea", ".vscode",
}
SKIP = {".DS_Store", "Thumbs.db"}
TREES = {"artifacts", "configs", "docs", "lean", "scripts", "src", "tests", ".github"}
TOP = {
    ".gitignore", ".gitattributes", "pyproject.toml", "requirements.txt",
    "README.md", "LICENSE", "LICENSE.md", "CITATION.cff",
}


def inventory() -> dict[str, str]:
    files = {}
    for base, dirs, names in os.walk(ROOT):
        here = Path(base)
        dirs[:] = [s for s in dirs if s not in LOCAL and not s.endswith(".egg-info")]
        for s in dirs:
            if (here / s).is_symlink() or (here == ROOT and s not in TREES):
                raise ValueError(f"Review unexpected directory {here / s}")
        for s in names:
            path = here / s
            if path == MANIFEST or s in SKIP or s.endswith((".pyc", ".pyo")):
                continue
            key = path.relative_to(ROOT).as_posix()
            if (path.is_symlink() or not path.is_file() or (here == ROOT and s not in TOP)
                    or s.startswith(".env") or path.suffix.lower() in
                    {".key", ".pem", ".log", ".zip", ".olean", ".ilean", ".trace"}
                    or any(ch in key for ch in "\r\n\\")):
                raise ValueError(f"Review unexpected path {key!r}")
            files[key] = hashlib.sha256(path.read_bytes()).hexdigest()
    return dict(sorted(files.items()))


def manifest(write: bool = False) -> None:
    calculated = inventory()
    expected = "".join(f"{digest}  {name}\n" for name, digest in calculated.items())
    if MANIFEST.is_symlink():
        raise ValueError("Manifest must be a regular file")
    if write:
        MANIFEST.write_text(expected, encoding="utf-8", newline="\n")
        print(f"Wrote {len(calculated)} file digests")
        return
    observed = MANIFEST.read_bytes().decode("utf-8")
    if expected != observed:
        lines = set(expected.splitlines()) ^ set(observed.splitlines())
        raise SystemExit("File inventory or SHA-256 mismatch. Inspect before refreshing.\n"
                         + "\n".join(sorted(lines)[:30]))
    print(f"PASS: SHA-256 and inventory of {len(calculated)} files", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace manifest after human review")
    manifest(parser.parse_args().write)
