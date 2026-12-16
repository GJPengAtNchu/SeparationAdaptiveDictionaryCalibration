"""Check all Lean modules and the transitive axioms used by their proofs."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess

LEAN = Path(__file__).resolve().parents[1] / "lean"


def inventory() -> list[str]:
    files = sorted((LEAN / "Calibration").rglob("*.lean"))
    names = ["Calibration." + ".".join(p.relative_to(LEAN / "Calibration").with_suffix("").parts)
             for p in files]
    imports = (LEAN / "Calibration.lean").read_text(encoding="utf-8").splitlines()
    if not names or imports != ["import " + name for name in names]:
        raise SystemExit("Calibration.lean must import every proof module once, in path order")
    # Additional conservative source check. The environment audit is authoritative.
    forbidden = re.compile(r"\b(sorry|sorryAx|admit|axiom|axioms|unsafe|native_decide)\b")
    for path in files + [LEAN / "Calibration.lean"]:
        found = forbidden.search(path.read_text(encoding="utf-8"))
        if found:
            raise SystemExit(f"Review token {found.group()} in {path.name}")
    print(f"PASS: source inventory of {len(names)} Lean modules", flush=True)
    return names


def check(skip_cache: bool = False) -> None:
    inventory()
    if not skip_cache:
        # Fetch only the transitive closure of the imports used in the project.
        direct = {s.split()[1] for p in (LEAN / "Calibration").rglob("*.lean")
                  for s in p.read_text(encoding="utf-8").splitlines()
                  if s.startswith("import Mathlib.")}
        subprocess.run(["lake", "exe", "cache", "get", *sorted(direct)], cwd=LEAN, check=True)
    subprocess.run(["lake", "build"], cwd=LEAN, check=True)
    subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=LEAN, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-cache", action="store_true", help="use an existing dependency cache")
    check(parser.parse_args().skip_cache)
