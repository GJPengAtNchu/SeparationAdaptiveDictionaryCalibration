"""Supplemental checks after the locked panel. Tail algebra is evaluated in binary64."""

import csv
from pathlib import Path

from scipy.special import erfc

from .model import C, arrays, mixture, np, table, whiten


def outside(cov, R):
    return sum(erfc(R / np.sqrt(2 * np.diag(cov))))


def tail(a, b, p, sig, R):
    B = whiten(len(a), sig)
    w, A = mixture(a, p, sig)
    v, D = mixture(b, p, sig)
    A, D = B @ A @ B.T, B @ D @ B.T
    denom = D[-1]
    # (f-g)^2/g <= f^2/g + g. Jensen bounds f^2 by sum_i w_i phi_i^2;
    # g >= v_all phi_all and each ratio phi_i^2/phi_all is Gaussian-shaped.
    total = sum(vi * outside(K, R) for vi, K in zip(v, D))
    least = np.inf
    for wi, K in zip(w, A):
        H = 2 * np.linalg.inv(K) - np.linalg.inv(denom)
        least = min(least, np.linalg.eigvalsh(H).min())
        if least <= 0:
            return np.inf, least
        mass = np.sqrt(np.linalg.det(denom) / np.linalg.det(H)) / np.linalg.det(K)
        total += wi / v[-1] * mass * outside(np.linalg.inv(H), R)
    return total, least


def run(results: Path):
    checks = []
    with (results / "raw.csv").open(encoding="utf8") as f:
        rows = list(csv.DictReader(f))
    for q in rows:
        m, s = int(q["m"]), float(q["s"])
        a, b = (h * s for h in arrays(m))
        p, sig = C["settings"][q["setting"]]
        for direction, x, y, k in [("forward", a, b, "chi_f"), ("reverse", b, a, "chi_r")]:
            val, least = tail(x, y, p, sig, 12)
            checks.append(
                dict(
                    m=m,
                    s=s,
                    setting=q["setting"],
                    direction=direction,
                    least_precision_eigenvalue=least,
                    analytic_envelope_float=val,
                    envelope_over_divergence=val / float(q[k]),
                )
            )
    table(results, "raw_tail_audit", checks)
    print(
        "Tail envelope rows:",
        len(checks),
        "max tail/chi",
        max(r["envelope_over_divergence"] for r in checks),
        "minimum precision eigenvalue",
        min(r["least_precision_eigenvalue"] for r in checks),
    )
