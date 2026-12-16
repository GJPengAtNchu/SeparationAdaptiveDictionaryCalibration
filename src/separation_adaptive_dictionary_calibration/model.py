import csv
import itertools
import json
from functools import lru_cache
from importlib.resources import files
from numbers import Integral
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# The same protocol is read from both an editable checkout and an installed wheel.
_source_config = Path(__file__).resolve().parents[2] / "configs" / "protocol.json"
_protocol = files(__package__).joinpath("configs", "protocol.json")
if not _protocol.is_file():
    _protocol = _source_config
C = json.loads(_protocol.read_text(encoding="utf8"))


def table(results, name, rows):
    out = results / (name + ".csv")
    out.parent.mkdir(exist_ok=True)
    with out.open("w", encoding="utf8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)


@lru_cache(None)
@mp.workdps(80)
def roots(m):
    h = [mp.mpf(-1) + mp.mpf(2) * j / (m - 1) for j in range(m)]
    eta = mp.mpf(C["eta"][str(m)])
    coeff = [mp.mpf(1)]
    for r in h:
        coeff = [a - b * r for a, b in zip(coeff + [0], [0] + coeff)]
    coeff[-1] += eta
    hp = sorted(mp.polyroots(coeff, maxsteps=500, extraprec=60))
    assert all(mp.im(x) == 0 for x in hp)
    residual = max(abs(mp.polyval(coeff, x)) for x in hp)
    moment = max(abs(sum(x**k for x in h) - sum(x**k for x in hp)) for k in range(1, m))
    gap = min(abs(x - y) for x in h for y in hp)
    assert (
        residual < mp.mpf("1e-70")
        and moment < mp.mpf("1e-70")
        and gap > 0
        and min(np.diff(hp)) > 0
    )
    return h, hp, residual, moment, gap


def arrays(m):
    return tuple(np.array(r, dtype=float) for r in roots(m)[:2])


def _integer(value, name):
    if isinstance(value, bool) or not isinstance(value, Integral):
        raise TypeError(f"{name} must be an integer")
    return int(value)


def direction_counts(m, n=2):
    """Return (M, Q) for the full grid and measured subset of Section 3."""
    m, n = _integer(m, "m"), _integer(n, "n")
    if m < 2 or n < 2:
        raise ValueError("m and n must be at least two")
    return 2 * m * (m + 1) * (n - 1) + 1, 4 * m * (n - 1) + 1


def _frequencies(m, n, M, indices, c):
    t = np.asarray(indices, dtype=float) / (M + 1)
    if n == 2:  # Retain the original arithmetic for the numerical study.
        v = np.column_stack([np.ones(len(t)), t]) / np.sqrt(1 + t[:, None] ** 2)
    else:
        w = np.column_stack([t**j for j in range(n)])
        v = w / np.linalg.norm(w, axis=1, keepdims=True)
    radii = np.sqrt(2 * c * np.arange(1, 2 * 2**m))
    return (v[:, None, :] * radii[None, :, None]).reshape(-1, n)


def measured_bank(m, n=2, *, indices=None, c=None):
    """Section 3 frequencies, grouped by node and then by radial index.

    Pass Q distinct one-based indices from the M-node grid in the desired
    order. The default uses the first Q nodes, as in Lean Paper.nodes.
    The number of frequencies grows exponentially with m.
    """
    M, Q = direction_counts(m, n)
    if indices is None:
        indices = range(1, Q + 1)
    idx = [_integer(i, "node index") for i in indices]
    if len(idx) != Q or len(set(idx)) != Q or min(idx) < 1 or max(idx) > M:
        raise ValueError(f"expected {Q} distinct one-based node indices in 1..{M}")
    scale = C["c"] if c is None else float(c)
    if not np.isfinite(scale) or scale <= 0:
        raise ValueError("radial scale must be positive and finite")
    return _frequencies(int(m), int(n), M, idx, scale)


@lru_cache(None)
def bank(m):
    """Full two-sensor grid for the archived Section 6 experiments."""
    M, _ = direction_counts(m)
    return _frequencies(int(m), 2, M, range(1, M + 1), C["c"])


def rays(a):
    return np.stack([np.cos(a), np.sin(a)], axis=-1)


def factors(a):
    r = rays(a)
    return r[:, :, None] * r[:, None, :]


def costs(a, b):
    return np.linalg.norm(factors(a)[:, None] - factors(b)[None, :], axis=(-1, -2))


def distance(a, b):
    """Bottleneck distance using a perfect matching at the smallest feasible cost."""
    cost = costs(a, b)
    levels = np.unique(cost)
    lo, hi = 0, len(levels) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        mask = csr_matrix(cost <= levels[mid])
        if (maximum_bipartite_matching(mask, perm_type="column") >= 0).all():
            hi = mid
        else:
            lo = mid + 1
    return levels[lo]


def cf(a, p, sigma, w):
    """Population cosine means from the Bernoulli–Gaussian product formula."""
    noise = np.einsum("ij,jk,ik->i", w, sigma, w)
    return np.exp(-noise / 2) * np.prod(1 + p * np.expm1(-((w @ rays(a).T) ** 2) / 2), axis=1)


@lru_cache(None)
def gates(m):
    return np.array(list(itertools.product([0, 1], repeat=m)))


def mixture(a, p, sigma):
    """Expand all activation subsets into weights and Gaussian covariances."""
    bit = gates(len(a))
    k = bit.sum(axis=1)
    return p**k * (1 - p) ** (len(a) - k), np.asarray(sigma) + np.einsum(
        "ij,jkl->ikl", bit, factors(a)
    )


def subset_cf(a, p, sigma, w):
    weight, cov = mixture(a, p, sigma)
    return (np.exp(-np.einsum("ij,kjl,il->ik", w, cov, w) / 2) * weight).sum(axis=1)


def whiten(m, sigma):
    W = np.array(sigma) + np.diag([m, 0])
    lam, U = np.linalg.eigh(W)
    return (U * lam**-0.5) @ U.T


def draw(a, p, sigma, n, rng):
    gates_sample = rng.random((n, len(a))) < p
    return (gates_sample * rng.normal(size=gates_sample.shape)) @ rays(
        a
    ) + rng.multivariate_normal(np.zeros(2), sigma, size=n)


def fit(x, y):
    return np.polyfit(np.log(x), np.log(y), 1)[0] if len(x) >= 3 else float("nan")
