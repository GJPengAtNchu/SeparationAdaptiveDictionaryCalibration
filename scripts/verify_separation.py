"""Reconstruct all pair geometries and independently verify the stored separation panel."""

import csv
import itertools
import math
from pathlib import Path

import numpy as np

DEFAULT = Path(__file__).resolve().parents[1] / "artifacts" / "canonical_paper_export" / "results"


def f(r, k):
    return float(r[k])


def geom(a, b):
    # Frobenius distance of unit rank-one projectors, evaluated via angle differences.
    d = math.sqrt(2) * abs(np.sin(np.subtract.outer(a, b)))
    # Independent exact bottleneck assignment for m<=5 by enumerating permutations.
    return min(
        max(d[i, j] for i, j in enumerate(pi)) for pi in itertools.permutations(range(len(a)))
    )


def minsep(a):
    return min(math.sqrt(2) * abs(math.sin(x - y)) for i, x in enumerate(a) for y in a[i + 1 :])


def same(x, y, rtol=1e-10, atol=0.0):
    assert math.isclose(x, y, rel_tol=rtol, abs_tol=atol), (x, y)


def verify(base: Path = DEFAULT) -> None:
    if not __debug__:
        raise SystemExit("Use Python without -O. Verification requires assertions.")

    def load(name):
        with (base / name).open(encoding="utf8", newline="") as stream:
            return list(csv.DictReader(stream))

    rows = load("separation_study.csv")
    fits = load("separation_fits.csv")
    precision = load("separation_precision.csv")
    fac = [r for r in rows if r["family"] == "factorial"]
    wide = [r for r in rows if r["family"] == "wide"]
    assert (
        len(fac) == 288
        and len(wide) == 9
        and len(rows) == 297
        and len(fits) == 16
        and len(precision) == 6
    )
    settings = ["baseline", "low_p", "high_noise", "correlated"]
    scales = [0.06, 0.08, 0.1, 0.13, 0.16, 0.2]
    fractions = [0.25, 0.5, 1.0]
    eta_m = {2: 0.25, 3: 0.12, 4: 0.06, 5: 0.025}
    keys = {(int(r["m"]), r["setting"], f(r, "s"), f(r, "fraction")) for r in fac}
    assert keys == set(itertools.product(range(2, 6), settings, scales, fractions))
    assert {f(r, "s") for r in wide} == {0.1, 0.15, 0.2, 0.3, 0.4, 0.6, 0.8, 1.0, 2 * math.pi / 5}
    assert {(int(r["m"]), r["setting"]) for r in fits} == set(
        itertools.product(range(2, 6), settings)
    )
    for r in rows:
        m = int(r["m"])
        s = f(r, "s")
        eta = f(r, "eta")
        h = np.linspace(-1, 1, m)
        c = np.poly(h)
        c[-1] += eta
        hp = np.sort_complex(np.roots(c))
        assert max(abs(hp.imag)) < 1e-10
        hp = hp.real
        assert min(np.diff(hp)) > 0 and min(np.diff(h)) > 0
        a = s * h
        b = s * hp
        rho = geom(a, b)
        d0 = minsep(a)
        d1 = minsep(b)
        for k, v in [
            ("rho_X", rho),
            ("delta_ref", d0),
            ("delta_prime", d1),
            ("delta_pair", min(d0, d1)),
            ("target_rho", rho),
        ]:
            same(f(r, k), v)
        assert max(abs(sum(h**k) - sum(hp**k)) for k in range(1, m)) < 1e-11
        assert (
            f(r, "moment_residual") < 1e-11
            and f(r, "mesh_rel") < 1e-4
            and f(r, "mass_error") < 1e-8
        )
        assert f(r, "chi_f") > 0 and f(r, "chi_r") > 0
        assert all(
            math.isfinite(float(v)) for k, v in r.items() if k not in ["family", "setting"]
        )
        same(f(r, "N45"), 0.405 / f(r, "chi_f"))
        same(f(r, "chi_mixed_norm"), f(r, "chi_f") / (eta**2 * s ** (2 * m)))
        same(f(r, "chi_geometry_norm"), f(r, "chi_f") / (rho**2 * d0 ** (2 * (m - 1))))
        if r["family"] == "factorial":
            c = np.poly(h)
            c[-1] += eta_m[m] / 2
            hp0 = np.sort(np.roots(c).real)
            same(f(r, "target_rho"), f(r, "fraction") * geom(0.06 * h, 0.06 * hp0))
        else:
            assert m == 5 and r["setting"] == "baseline"
            c0 = np.poly(h)
            c0[-1] += eta_m[m]
            same(f(r, "target_rho"), geom(0.1 * h, 0.1 * np.sort(np.roots(c0).real)))
    for row in fits:
        m = int(row["m"])
        sub = [
            r
            for r in fac
            if int(r["m"]) == m and r["setting"] == row["setting"] and f(r, "s") <= 0.13
        ]
        assert len(sub) == 12 == int(row["n"])
        X = np.array([[1, np.log(f(r, "rho_X")), np.log(f(r, "delta_ref"))] for r in sub])
        X2 = np.array([[1, np.log(f(r, "eta")), np.log(f(r, "s"))] for r in sub])
        y = np.log([f(r, "chi_f") for r in sub])
        yr = np.log([f(r, "chi_r") for r in sub])
        b = np.linalg.lstsq(X, y, rcond=None)[0]
        br = np.linalg.lstsq(X, yr, rcond=None)[0]
        b2 = np.linalg.lstsq(X2, y, rcond=None)[0]
        for k, v in [
            ("rho_exp", b[1]),
            ("delta_exp", b[2]),
            ("rho_exp_reverse", br[1]),
            ("delta_exp_reverse", br[2]),
            ("eta_exp", b2[1]),
            ("s_exp", b2[2]),
        ]:
            same(f(row, k), v)
        assert abs(b[1] - 2) < 0.03 and abs(b[2] - 2 * (m - 1)) < 0.25
    for r in precision:
        for direction, name in [("f", "forward"), ("r", "reverse")]:
            err = abs(f(r, "chi_" + direction + "_double") / f(r, "chi_" + direction + "_mp") - 1)
            same(err, f(r, "relative_" + name), rtol=1e-2, atol=5e-16)
            assert err < 1e-8
        assert int(r["dps"]) == 60
        assert any(
            x["family"] == r["family"]
            and x["m"] == r["m"]
            and x["setting"] == r["setting"]
            and f(x, "s") == f(r, "s")
            and f(x, "eta") == f(r, "eta")
            for x in rows
        )
    # Check the claims printed in Section 6, including both endpoints of
    # each range and all 48 fixed-resolution sweeps within the factorial panel.
    rho_slopes = [f(r, "rho_exp") for r in fits]
    deficits = [2 * (int(r["m"]) - 1) - f(r, "delta_exp") for r in fits]
    assert [round(x, 3) for x in (min(rho_slopes), max(rho_slopes))] == [1.976, 2.024]
    assert [round(x, 3) for x in (min(deficits), max(deficits))] == [0.020, 0.219]
    for m, setting, fraction in itertools.product(range(2, 6), settings, fractions):
        series = sorted(
            (r for r in fac if int(r["m"]) == m and r["setting"] == setting
             and f(r, "fraction") == fraction), key=lambda r: f(r, "delta_ref")
        )
        assert len(series) == len(scales)
        assert all(f(x, "chi_f") < f(y, "chi_f") for x, y in zip(series, series[1:]))
    wide = sorted(wide, key=lambda r: f(r, "s"))
    assert [round(f(r, "delta_pair"), 4) for r in (wide[0], wide[-1])] == [0.0447, 0.8109]
    assert [format(f(r, "chi_f"), ".3e") for r in (wide[0], wide[-1])] == [
        "1.176e-12", "5.324e-06"
    ]
    assert [format(f(r, "N45"), ".2e") for r in (wide[0], wide[-1])] == [
        "3.44e+11", "7.61e+04"
    ]
    assert format(f(wide[0], "N45") / f(wide[-1], "N45"), ".2e") == "4.53e+06"
    print("PASS: Section 6 slope ranges, 48 fixed-distance sweeps and reported endpoints")
    assert all(f(x, "N45") > f(y, "N45") for x, y in zip(wide, wide[1:]))
    print(
        "PASS: 297 reconstructed pair geometries, 16 independently recomputed OLS fits, six high-precision records, sample scales, all retained rows."
    )
    print("maximum mesh discrepancy", max(f(r, "mesh_rel") for r in rows))
    print(
        "maximum relative target error",
        max(abs(f(r, "rho_X") / f(r, "target_rho") - 1) for r in rows),
    )
    print("wide sample-scale reduction", f(wide[0], "N45") / f(wide[-1], "N45"))


if __name__ == "__main__":
    verify()
