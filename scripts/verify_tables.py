"""Check fixed-perturbation study design, slopes, identities and precision records."""

import csv
import itertools
import math
from pathlib import Path

import numpy as np

DEFAULT = Path(__file__).resolve().parents[1] / "artifacts" / "canonical_paper_export" / "results"


def verify(base: Path = DEFAULT) -> None:
    if not __debug__:
        raise SystemExit("Use Python without -O. Verification requires assertions.")

    def read(name):
        with (base / (name + ".csv")).open(encoding="utf8", newline="") as stream:
            return list(csv.DictReader(stream))

    raw, pop = read("raw"), read("population")
    fitr, fitp, eq = read("raw_fits"), read("population_fits"), read("equal_resolution")
    scales = (0.025, 0.04, 0.063, 0.1, 0.16, 0.25, 0.4)
    settings = ("baseline", "low_p", "high_noise", "correlated")
    sizes = range(2, 6)
    paths = ("separated", "near_split", "exact_split", "matched")
    metrics = ("chi_f", "chi_r", "kl_f", "kl_r", "h2")
    assert len(raw) == 112 and len(pop) == 448 and len(fitp) == 64 and len(fitr) == 16
    assert all(
        r["accepted"] == "1" and int(r["fit"]) == (float(r["s"]) <= 0.1) for r in raw + pop
    )
    assert {(int(r["m"]), r["setting"], float(r["s"])) for r in raw} == set(
        itertools.product(sizes, settings, scales)
    )
    assert {(int(r["m"]), r["setting"], float(r["s"]), r["path"]) for r in pop} == set(
        itertools.product(sizes, settings, scales, paths)
    )
    for r in pop:
        m = int(r["m"])
        assert int(r["J"]) == (2 * m * (m + 1) + 1) * (2 * 2**m - 1)
        assert float(r["delta"]) > 3e-14 and float(r["subset_check"]) < 3e-14
        assert math.isclose(
            float(r["sensitivity"]), float(r["rho"]) / float(r["delta"]), rel_tol=1e-12
        )
        if r["path"] == "matched":
            assert abs(float(r["mp_peak"]) / float(r["delta"]) - 1) < 0.005
    assert max(abs(float(r["N45"]) * float(r["chi_f"]) - 0.405) for r in raw) < 1e-12
    assert all(
        float(r["mesh_rel"]) <= 0.015
        and abs(float(r["mass_p"]) - 1) < 1e-9
        and abs(float(r["mass_q"]) - 1) < 1e-9
        for r in raw
    )

    def group(data, m, setting):
        return [r for r in data if int(r["m"]) == m and r["setting"] == setting]

    def check_fit(rows, fit, field, key):
        selected = [r for r in rows if r["fit"] == "1"]
        assert len(selected) == int(fit["n"]) == 4
        x, y = (np.log([float(r[k]) for r in selected]) for k in ["s", field])
        assert abs(np.polyfit(x, y, 1)[0] - float(fit[key])) < 1e-10

    assert len(eq) == 48
    for m, setting in itertools.product(sizes, settings):
        rows = group(raw, m, setting)
        (fit,) = group(fitr, m, setting)
        for k in metrics:
            check_fit(rows, fit, k, k)
        for path in paths:
            rp = [r for r in group(pop, m, setting) if r["path"] == path]
            (fp,) = [r for r in group(fitp, m, setting) if r["path"] == path]
            check_fit(rp, fp, "delta", "feature_slope")
            check_fit(rp, fp, "rho", "rho_slope")
        x, y = (np.log([float(r[k]) for r in rows]) for k in ["rho", "N45"])
        assert np.all(np.diff(x) > 0)
        for rho in (0.010, 0.015, 0.025):
            (target,) = [r for r in group(eq, m, setting) if float(r["rho"]) == rho]
            val = np.exp(np.interp(np.log(rho), x, y))
            assert abs(val / float(target["N45"]) - 1) < 1e-10

    # Section 6 reports four specific sensitivities and the ratio computed
    # before rounding, together with a bound on both directed Pearson fits.
    at_scale = {r["path"]: float(r["sensitivity"]) for r in group(pop, 5, "baseline")
                if float(r["s"]) == 0.04}
    assert [format(at_scale[path], ".3g") for path in paths] == ["19.7", "118", "326", "1.46e+07"]
    assert format(at_scale["matched"] / at_scale["exact_split"], ".3g") == "4.47e+04"
    assert max(abs(float(r[k]) - 2 * int(r["m"])) for r in fitr
               for k in ("chi_f", "chi_r")) < 0.10
    print("PASS: Section 6 sensitivity example and 32 directed Pearson slopes")

    precision = read("raw_mp")
    assert len(precision) == 20
    assert {(int(r["m"]), r["quantity"]) for r in precision} == set(
        itertools.product(sizes, metrics)
    )
    for r in precision:
        assert int(r["dps"]) == 60 and float(r["s"]) == 0.04
        rel = abs(float(r["same_mesh"]) / float(r["reference"]) - 1)
        assert rel < 0.005 and abs(rel - float(r["relative"])) < 1e-14
    assert len(read("raw_mesh")) == 448 and len(read("raw_tail_audit")) == 224
    assert len(read("resolution")) == 2000 and len(read("roots")) == 4
    print(
        "PASS: 448 population and 112 full-law rows, all slope fits, 48 interpolated entries, 20 precision records."
    )


if __name__ == "__main__":
    verify()
