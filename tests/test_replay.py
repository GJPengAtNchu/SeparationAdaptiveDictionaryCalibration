"""Exercise the public replay command away from the repository working directory."""

import csv
import hashlib
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]


def test_replay_preserves_canonical_inputs(tmp_path):
    # Stage only numerical files to avoid touching an existing local generated/ tree.
    root = tmp_path / "demo"
    for name in ("configs", "src", "artifacts/canonical_paper_export"):
        shutil.copytree(REPO / name, root / name)
    (root / "scripts").mkdir()
    for name in ("reproduce.py", "verify_tables.py", "verify_separation.py", "verify_article.py"):
        shutil.copy2(REPO / "scripts" / name, root / "scripts" / name)

    def digests():
        return {
            p: hashlib.sha256(p.read_bytes()).digest()
            for p in (root / "artifacts").rglob("*")
            if p.is_file()
        }

    before = digests()
    subprocess.run(
        [sys.executable, str(root / "scripts" / "reproduce.py")], cwd=tmp_path, check=True
    )
    assert digests() == before
    output = root / "generated" / "replay"
    for stem in ("transition", "geometry", "population", "raw_scaling", "separation_scaling", "resolution"):
        assert (output / "figures" / (stem + ".png")).read_bytes().startswith(b"\x89PNG")
        assert (output / "figures" / (stem + ".pdf")).read_bytes().startswith(b"%PDF")

    def rows(stem):
        with (output / "tables" / (stem + ".csv")).open(encoding="utf8", newline="") as f:
            return list(csv.reader(f))[1:]

    with (output / "tables" / "separation_slopes.csv").open(encoding="utf8") as stream:
        assert next(csv.reader(stream)) == [
            "m", "rho_reference", "rho_fitted", "delta_reference", "delta_fitted"
        ]
    assert rows("population_slopes") == [
        ["2", "0.971", "1.419", "2.000", "2.000", "3.950"],
        ["3", "0.972", "1.418", "1.999", "3.000", "5.938"],
        ["4", "0.973", "1.419", "2.000", "3.998", "7.934"],
        ["5", "0.974", "1.419", "2.000", "4.996", "9.909"],
    ]
    assert rows("separation_slopes") == [
        ["2", "2", "1.978", "2", "1.901"],
        ["3", "2", "1.997", "4", "3.861"],
        ["4", "2", "2.024", "6", "5.819"],
        ["5", "2", "1.991", "8", "7.797"],
    ]
