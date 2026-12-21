"""Verify and render the paper results. Use --recompute to run all quadratures."""

from __future__ import annotations

import argparse
import os
import sys
import tempfile
from pathlib import Path

import matplotlib as mpl
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from separation_adaptive_dictionary_calibration import figures, illustrations, separation_figures
from separation_adaptive_dictionary_calibration.model import C, table


ROOT = Path(__file__).resolve().parents[1]
CANONICAL = ROOT / "artifacts" / "canonical_paper_export"


def regenerate(results: Path) -> None:
    """Compute the 13 numerical exports without reading canonical rows."""
    from separation_adaptive_dictionary_calibration import (
        population,
        raw,
        separation_precision,
        separation_study,
        tail_audit,
    )

    population.run(results)
    raw.run(results)
    tail_audit.run(results)
    raw_rows = figures.read(results, "raw")
    equal = []
    for m in C["m"]:
        for setting in C["settings"]:
            rows = figures.pick(raw_rows, m=m, setting=setting, accepted=1)
            x = figures.col(rows, "rho")
            for rho in [0.01, 0.015, 0.025]:
                if min(x) <= rho <= max(x):
                    n = np.exp(
                        np.interp(np.log(rho), np.log(x), np.log(figures.col(rows, "N45")))
                    )
                    equal.append(
                        dict(
                            m=m,
                            setting=setting,
                            rho=rho,
                            N45=n,
                            method="log-linear interpolation inside measured grid",
                        )
                    )
    table(results, "equal_resolution", equal)
    separation_study.run(results)
    separation_precision.run(results)


def manuscript_tables(results: Path, dest: Path) -> None:
    """Render the two baseline slope tables to three decimals as in Section 6."""
    dest.mkdir(exist_ok=True, parents=True)

    def fitted(name, field, m, **keys):
        rows = figures.pick(figures.read(results, name), m=m, setting="baseline", **keys)
        (row,) = rows
        return f"{float(row[field]):.3f}"

    paths = ["separated", "near_split", "exact_split", "matched"]
    collision, separation = [], []
    for m in C["m"]:
        slopes = {key: fitted("population_fits", "feature_slope", m, path=key) for key in paths}
        collision.append(dict(m=m, **slopes, pearson=fitted("raw_fits", "chi_f", m)))
        separation.append(
            dict(
                m=m,
                rho_reference=2,
                rho_fitted=fitted("separation_fits", "rho_exp", m),
                delta_reference=2 * (m - 1),
                delta_fitted=fitted("separation_fits", "delta_exp", m),
            )
        )
    table(dest, "population_slopes", collision)
    table(dest, "separation_slopes", separation)


def compare_key_results(results: Path) -> None:
    """Compare the core observables and slopes against the fixed publication export."""
    panels = [
        ("population", ["m", "setting", "path", "s"], ["delta", "rho"], 1e-4),
        ("population_fits", ["m", "setting", "path"], ["feature_slope", "rho_slope"], 1e-4),
        ("raw", ["m", "setting", "s"], ["chi_f", "chi_r", "N45", "kl_f", "kl_r", "h2"], 1e-5),
        ("raw_fits", ["m", "setting"], ["chi_f", "chi_r"], 1e-5),
        (
            "separation_study",
            ["family", "m", "setting", "s", "fraction"],
            ["rho_X", "delta_ref", "delta_prime", "chi_f", "chi_r", "N45"],
            1e-5,
        ),
        (
            "separation_fits",
            ["m", "setting"],
            ["rho_exp", "delta_exp", "rho_exp_reverse", "delta_exp_reverse"],
            1e-5,
        ),
    ]
    for name, keys, columns, tolerance in panels:
        measured = figures.read(results, name)
        reference = figures.read(CANONICAL / "results", name)
        for row, baseline in zip(measured, reference, strict=True):
            if any(row[k] != baseline[k] for k in keys):
                raise ValueError(f"{name}: row keys differ from the archived study")
        for key in columns:
            a, b = figures.col(measured, key), figures.col(reference, key)
            np.testing.assert_allclose(
                a, b, rtol=tolerance, atol=0, equal_nan=False, err_msg=f"{name}/{key}"
            )
        print(f"PASS: {name} matches the archived {', '.join(columns)} (rtol {tolerance:g})")


def main() -> None:
    if not __debug__:
        raise SystemExit("Use Python without -O. Numerical checks require assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--recompute", action="store_true", help="also rerun all numerical studies"
    )
    args = parser.parse_args()
    # Eliminate PDF creation-time variation. Fonts and renderer versions may still differ.
    os.environ.setdefault("SOURCE_DATE_EPOCH", "1704067200")
    generated = ROOT / "generated"
    if generated.is_symlink():
        raise SystemExit("Use a regular generated/ directory.")
    generated.mkdir(exist_ok=True)
    if args.recompute:
        parent = generated / "recompute"
        if parent.is_symlink():
            raise SystemExit("Use a regular generated/recompute/ directory.")
        parent.mkdir(exist_ok=True)
        output = Path(tempfile.mkdtemp(prefix="run-", dir=parent))
        results = output / "results"
        print(f"Recomputing into {output}", flush=True)
        regenerate(results)
    else:
        output = generated / "replay"
        if output.is_symlink() or any(p.is_symlink() for p in output.rglob("*")):
            raise SystemExit("Use a regular generated/replay/ directory.")
        results = CANONICAL / "results"
    from verify_article import verify as verify_article
    from verify_separation import verify as verify_controlled
    from verify_tables import verify as verify_fixed

    verify_fixed(results)
    verify_controlled(results)
    verify_article(results)
    manuscript_tables(results, output / "tables")
    if args.recompute:
        compare_key_results(results)
    # Reset style before each independent group of panels.
    with mpl.rc_context():
        mpl.rcdefaults()
        illustrations.draw(results, output / "figures")
    with mpl.rc_context():
        mpl.rcdefaults()
        figures.make_plots(results, output / "figures")
    with mpl.rc_context():
        mpl.rcdefaults()
        separation_figures.draw(results, output / "figures")
    print(f"Five paper figures and one extra diagnostic (PDF/PNG) and two slope tables written to {output}")


if __name__ == "__main__":
    main()
