"""Validate release integrity, local links, numerical results and optionally proofs."""
from __future__ import annotations

import argparse
import re
import subprocess
import sys

from build_manifest import ROOT, inventory, manifest
import check_lean


def links() -> None:
    total = 0
    for name in inventory():
        if not name.endswith(".md"):
            continue
        md = ROOT / name
        for link in re.findall(r"\]\(([^)]+)\)", md.read_text(encoding="utf-8")):
            if link.startswith(("https://", "http://", "#", "mailto:")):
                continue
            local = (md.parent / link.split("#")[0]).resolve()
            if not local.is_relative_to(ROOT) or not local.exists():
                raise ValueError(f"Broken local link in {name}: {link}")
            total += 1
    print(f"PASS: {total} local Markdown links", flush=True)


def run(*args: str) -> None:
    subprocess.run([sys.executable, *args], cwd=ROOT, check=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="independently recompute numerical outputs")
    parser.add_argument("--lean", action="store_true", help="also compile the proofs and audit axioms")
    parser.add_argument("--skip-cache", action="store_true", help="skip the Mathlib download with --lean")
    args = parser.parse_args()
    if args.skip_cache and not args.lean:
        parser.error("--skip-cache requires --lean")
    manifest()
    links()
    check_lean.inventory()
    run("-m", "pytest", "-q")
    run("scripts/reproduce.py")
    if args.full:
        run("scripts/reproduce.py", "--recompute")
    if args.lean:
        check_lean.check(args.skip_cache)
    manifest()
    print("PASS: all requested checks")


if __name__ == "__main__":
    main()
