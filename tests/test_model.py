import itertools

import mpmath as mp
import numpy as np

from separation_adaptive_dictionary_calibration.model import (
    C,
    arrays,
    bank,
    cf,
    costs,
    distance,
    mixture,
    roots,
    subset_cf,
    whiten,
)


@mp.workdps(80)
def test_bank_and_roots():
    for m, J in zip(C["m"], [91, 375, 1271, 3843]):
        assert len(bank(m)) == J
        h, k, err, mom, gap = roots(m)
        assert err < 1e-70 and mom < 1e-70 and gap > 0
        assert (
            abs(sum(x**m for x in h) - sum(x**m for x in k) - m * mp.mpf(C["eta"][str(m)]))
            < 1e-70
        )


def test_bottleneck():
    rng = np.random.default_rng(12)
    for m in C["m"]:
        for rep in range(8):
            a, b = rng.normal(size=(2, m))
            D = costs(a, b)
            oracle = min(
                max(D[j, k] for j, k in enumerate(perm))
                for perm in itertools.permutations(range(m))
            )
            assert abs(distance(a, b) - oracle) < 1e-14 and distance(a, a[::-1] + np.pi) < 1e-14
    assert distance([0, 0, 1], [0, 1, 1]) > 0.5


def test_law():
    for m in C["m"]:
        angles = arrays(m)[0] * 0.12
        for p, sigma in C["settings"].values():
            w = bank(m)
            assert np.max(abs(cf(angles, p, sigma, w) - subset_cf(angles, p, sigma, w))) < 3e-14
            wt, K = mixture(angles, p, sigma)
            assert abs(sum(wt) - 1) < 3e-14 and np.linalg.eigvalsh(K).min() > 0
            B = whiten(m, sigma)
            assert np.max(abs(B @ (np.array(sigma) + np.diag([m, 0])) @ B.T - np.eye(2))) < 1e-13
