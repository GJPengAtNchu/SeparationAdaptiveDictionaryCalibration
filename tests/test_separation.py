"""Check the controlled-separation design and compare two fresh integrals to the paper."""

import csv
from pathlib import Path

import numpy as np
import pytest

from separation_adaptive_dictionary_calibration.model import C, distance
from separation_adaptive_dictionary_calibration.separation_study import (
    RES_FRACTIONS,
    S_LOCAL,
    evaluate,
    h_coeff,
    minsep,
    shifted,
    target_pair,
)

RESULTS = Path(__file__).resolve().parents[1] / "artifacts" / "canonical_paper_export" / "results"


def test_fixed_distance_and_internal_separation():
    for m in C["m"]:
        h, _ = h_coeff(m)
        eta_max = float(C["eta"][str(m)])
        reference = distance(0.06 * h, 0.06 * shifted(m, eta_max / 2))
        previous = 0.0
        for s in S_LOCAL:
            gap = minsep(s * h)
            assert gap > previous
            previous = gap
            for fraction in RES_FRACTIONS:
                x, y, eta, rho, residual = target_pair(m, s, fraction * reference, eta_max)
                assert 0 < eta <= eta_max * (1 + 1e-9)
                assert residual < 1e-11 and minsep(x) == gap and minsep(y) > 0
                assert rho == pytest.approx(fraction * reference, rel=1e-10, abs=0)


@pytest.mark.parametrize("family,m,s", [("factorial", 3, 0.06), ("wide", 5, 2 * np.pi / 5)])
def test_controlled_quadrature(family, m, s):
    with (RESULTS / "separation_study.csv").open(encoding="utf8", newline="") as stream:
        (row,) = [
            r
            for r in csv.DictReader(stream)
            if int(r["m"]) == m
            and r["family"] == family
            and float(r["s"]) == s
            and r["setting"] == "baseline"
            and float(r["fraction"]) == 1.0
        ]
    p, sigma = C["settings"]["baseline"]
    result = evaluate(
        family,
        m,
        s,
        float(row["target_rho"]),
        float(C["eta"][str(m)]),
        "baseline",
        p,
        np.array(sigma),
        1.0,
    )
    for key in ("chi_f", "chi_r", "N45", "rho_X", "delta_pair"):
        assert result[key] == pytest.approx(float(row[key]), rel=1e-5, abs=0)
