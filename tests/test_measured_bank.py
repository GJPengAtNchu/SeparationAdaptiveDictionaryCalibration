"""Section 3 interpolation, Section 6 full grid and Section 7 covariance example."""
from fractions import Fraction as F
from itertools import product
from math import prod

import numpy as np
import pytest

from separation_adaptive_dictionary_calibration.model import bank, direction_counts, measured_bank


@pytest.mark.parametrize("m,M,Q,J,j", [
    (2, 13, 9, 91, 63), (3, 25, 13, 375, 195),
    (4, 41, 17, 1271, 527), (5, 61, 21, 3843, 1323),
])
def test_measured_subset_and_full_experiment(m, M, Q, J, j):
    assert direction_counts(m) == (M, Q)
    full = bank(m)
    assert full.shape == (J, 2)
    assert measured_bank(m).shape == (j, 2)
    np.testing.assert_array_equal(measured_bank(m), full[:j])
    indices = np.linspace(M, 1, Q, dtype=int)
    want = full.reshape(M, -1, 2)[indices - 1].reshape(-1, 2)
    np.testing.assert_array_equal(measured_bank(m, indices=indices), want)
    np.testing.assert_allclose(full[::J // M, 1] / full[::J // M, 0], np.arange(1, M + 1) / (M + 1))


def test_invalid_bank_parameters():
    for m, n in ((1, 2), (2, 1), (3.0, 2), (2, True)):
        with pytest.raises((TypeError, ValueError)):
            measured_bank(m, n)
    for indices in ([], range(9), range(6, 15), [1] * 9, [*range(1, 9), 9.0]):
        with pytest.raises((TypeError, ValueError)):
            measured_bank(2, indices=indices)
    for c in (0, -1, np.inf, np.nan):
        with pytest.raises(ValueError):
            measured_bank(2, c=c)


def test_exact_variance_moment_transfer():
    # Two different BG models with unequal activation rates and noise.
    # Compute the paper's D_q by summing over activation subsets in rational arithmetic.
    m, n = 2, 3
    M, Q = direction_counts(m, n)
    assert (M, Q) == (25, 17)
    grid = [F(i, M + 1) for i in range(1, M + 1)]
    nodes = grid[:Q]

    def H(t):
        return 1 + t**2 + t**4

    def moment(t, q, p, noise, cols):
        projected = [(a + b*t + c*t**2)**2 for a, b, c in cols]
        return sum(p**sum(bits) * (1-p)**(m-sum(bits))
                   * (noise + sum(b*x for b, x in zip(bits, projected)) / H(t))**q
                   for bits in product((0, 1), repeat=m))

    def difference(t, q):
        return (moment(t, q, F(1, 3), 1, [(1, 0, 1), (1, 1, 2)])
                - moment(t, q, F(2, 5), 2, [(0, 1, 1), (1, -1, 1)]))

    for t in grid[Q:]:
        lagrange = [prod((t-z)/(x-z) for z in nodes if z != x) for x in nodes]
        for q in range(1, 2*m + 1):
            reconstructed = sum(L * (H(x)/H(t))**q * difference(x, q)
                                for x, L in zip(nodes, lagrange))
            assert reconstructed == difference(t, q)


def test_hankel_blind_covariance():
    # w(t)' A w(t) = 2t² - 2t² = 0 for every measured frequency.
    A = np.array([[0, 0, 1], [0, -2, 0], [1, 0, 0]], dtype=float)
    W = measured_bank(2, 3, c=0.5)
    assert W.shape == (119, 3)
    rows = W[::7]
    np.testing.assert_allclose(rows[:, 1] / rows[:, 0], np.arange(1, 18) / 26)
    np.testing.assert_allclose(np.linalg.norm(W, axis=1)**2, np.tile(np.arange(1, 8), 17))
    assert np.linalg.matrix_rank(np.einsum("ri,rj->rij", rows, rows).reshape(17, 9)) == 5
    covariance = np.eye(3) + 0.25 * A
    assert np.linalg.eigvalsh(covariance).min() > 0
    np.testing.assert_allclose(np.sum((W @ covariance) * W, axis=1), np.sum(W**2, axis=1))
