"""Cross-check the finite-grid claims in Section 6 of the IP manuscript."""

import csv
from itertools import permutations, product
import json
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "artifacts" / "canonical_paper_export" / "results"


def compare_components(a, b, sigma, rho):
    """Relabel by the bottleneck matching, then enumerate all common activations."""
    m = len(a)
    d = np.sqrt(2.0) * np.abs(np.sin(np.subtract.outer(a, b)))
    best, perm = min(
        (max(d[i, j] for i, j in enumerate(perm)), perm) for perm in permutations(range(m))
    )
    np.testing.assert_allclose(best, rho, atol=2e-14, rtol=1e-10)
    lo = np.linalg.eigvalsh(sigma)[0]
    if not (m * rho < 0.30 and lo >= 0.30 - 1e-14 and m * rho < lo):
        raise ValueError("The Section 6 covariance margin does not hold")
    masks = np.array(list(product((0, 1), repeat=m)))

    def covariances(angles):
        x = np.array([np.cos(angles), np.sin(angles)])
        return sigma + np.einsum("ia,ba,ja->bij", x, masks, x)

    c, cp = covariances(a), covariances(b[list(perm)])
    if np.max(np.linalg.norm(c - cp, axis=(1, 2))) > m * rho + 1e-13:
        raise ValueError("Matched component bound failed")
    for left, right in ((c, cp), (cp, c)):
        if np.linalg.eigvalsh(2 * right - left).min() <= 0:
            raise ValueError("Gaussian ratio condition failed")
    return len(masks)


def verify(base=DEFAULT):
    def read(name):
        with (base / (name + ".csv")).open(encoding="utf8", newline="") as stream:
            return list(csv.DictReader(stream))

    config = json.loads((ROOT / "configs/protocol.json").read_text(encoding="utf8"))
    raw, sweep = read("raw"), read("separation_study")
    if len(raw) != 112 or len(sweep) != 297:
        raise ValueError("Unexpected number of Pearson comparisons")
    count, maxima = 0, []
    for rows, field in ((raw, "rho"), (sweep, "rho_X")):
        maxima.append(max(int(r["m"]) * float(r[field]) for r in rows))
        for row in rows:
            m, s = int(row["m"]), float(row["s"])
            eta = float(row.get("eta", config["eta"][str(m)]))
            h = np.linspace(-1, 1, m)
            poly = np.poly(h)
            poly[-1] += eta
            roots = np.sort_complex(np.roots(poly))
            if np.max(abs(roots.imag)) > 1e-12 or np.min(np.diff(roots.real)) <= 0:
                raise ValueError("Expected real simple roots in the experimental design")
            sigma = np.array(config["settings"][row["setting"]][1])
            count += compare_components(s*h, s*roots.real, sigma, float(row[field]))
    print(f"PASS: {len(raw)+len(sweep)} pairs, {count} matched component pairs, both directions")
    print("max m*rho_X (fixed perturbation, fixed distance)", *maxima)

    # Figure 5(a) uses the reference gap. The wide panel instead uses the smaller gap.
    for frac, expected in zip((0.25, 0.5, 1.0), (410, 411, 417)):
        panel = {float(r["s"]): r for r in sweep if r["family"] == "factorial"
                 and r["setting"] == "baseline" and int(r["m"]) == 5
                 and float(r["fraction"]) == frac}
        def ratio(field):
            return float(panel[0.13][field]) / float(panel[0.06][field])
        if round(ratio("chi_f")) != expected or round(ratio("delta_ref"), 2) != 2.17:
            raise ValueError("Figure 5(a) endpoint comparison changed")

    # Check the article's rounded empirical precision claims on its own archive.
    # A new platform may round small differences differently. Report them separately.
    cols = ("chi_f", "chi_r")
    meshes = {}
    for r in read("raw_mesh"):
        key = (r["m"], r["setting"], r["s"])
        meshes.setdefault(key, {})[float(r["R"]), float(r["step"])] = [float(r[k]) for k in cols]
    if len(meshes) != 112 or any(len(v) != 4 for v in meshes.values()):
        raise ValueError("Incomplete raw mesh panel")
    values = np.array([[d[tuple(k)] for k in config["raw_mesh"]] for d in meshes.values()])
    precision = [r for r in read("raw_mp") if r["quantity"] in cols]
    mp2 = read("separation_precision")
    if len(precision) != 8 or len(mp2) != 6:
        raise ValueError("Incomplete multiprecision panel")
    checks = [
        ("raw mesh", np.max(abs(values / values[:, -1:] - 1)), 1e-6),
        ("raw domain", np.max(abs(values[:, 0] / values[:, 1] - 1)), 1e-6),
        ("raw 60-digit", max(abs(float(r["same_mesh"]) / float(r["reference"]) - 1)
                             for r in precision), 1e-8),
        ("controlled mesh", max(float(r["mesh_rel"]) for r in sweep), 1.15e-8),
        ("controlled 60-digit", max(abs(float(r[f"{k}_double"]) / float(r[f"{k}_mp"]) - 1)
                                    for k in cols for r in mp2), 1.16e-9),
        ("relative distance", max(abs(float(r["rho_X"])/float(r["target_rho"]) - 1)
                                  for r in sweep), 1e-10),
    ]
    published = base.resolve() == DEFAULT.resolve()
    for name, value, limit in checks:
        print(f"{name} discrepancy {value:.8g} (article < {limit:g})")
        if not np.isfinite(value) or (published and value >= limit):
            raise ValueError(f"Check {name}")
        if value >= limit:
            print(f"REVIEW: {name} differs from the archived precision claim")
    if published and format(max(float(r["moment_residual"]) for r in sweep), ".3g") != "1.38e-14":
        raise ValueError("The recorded angular power-sum residual changed")
    print("PASS: Figure 5(a) ratios and Section 6 numerical diagnostics")


if __name__ == "__main__":
    verify()
