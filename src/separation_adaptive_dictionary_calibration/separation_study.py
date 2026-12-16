"""Two-parameter BG information scaling.
Factorial: fixed reference separation and fixed bottleneck resolutions, all four nuisance settings.
Wide sweep: baseline m=5, original bottleneck resolution, exact angular moment matching.
No estimator/CI computation or certified quadrature is claimed.
"""

from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

from .model import C, bank, cf, costs, distance, table, whiten
from .raw import integral

S_LOCAL = (0.06, 0.08, 0.1, 0.13, 0.16, 0.20)
RES_FRACTIONS = (0.25, 0.5, 1.0)
S_WIDE = (0.1, 0.15, 0.2, 0.3, 0.4, 0.6, 0.8, 1.0, 2 * np.pi / 5)
LOCAL_MESH = ((10, 0.20), (12, 0.20), (12, 0.125))
WIDE_MESH = ((16, 0.16), (20, 0.16), (20, 0.125))


@lru_cache(None)
def h_coeff(m):
    h = np.linspace(-1, 1, m)
    return h, np.poly(h)


def shifted(m, eta):
    h, c = h_coeff(m)
    c = c.copy()
    c[-1] += eta
    z = np.roots(c)
    if np.max(abs(z.imag)) > 1e-10:
        raise ValueError("Nonreal roots")
    ordered = np.sort(z.real)
    if np.any(np.diff(ordered) <= 0):
        raise ValueError("Repeated roots")
    return ordered


def minsep(a):
    c = costs(a, a)
    np.fill_diagonal(c, np.inf)
    return float(c.min())


def target_pair(m, s, target, eta_max):
    h, _ = h_coeff(m)
    a = s * h

    def fun(eta):
        return distance(a, s * shifted(m, eta)) - target

    eta = brentq(fun, 0, eta_max * (1 + 1e-9), xtol=5e-16, rtol=1e-14)
    hp = shifted(m, eta)
    b = s * hp
    rho = distance(a, b)
    err = max(abs(np.sum(h**k) - np.sum(hp**k)) for k in range(1, m))
    cb = costs(a, b)
    assert np.array_equal(np.argmin(cb, axis=0), np.arange(m)) and np.array_equal(
        np.argmin(cb, axis=1), np.arange(m)
    )
    assert abs(rho / target - 1) < 1e-10 and err < 1e-11
    return a, b, eta, rho, err


def evaluate(family, m, s, target, eta_max, setting, p, sigma, fraction):
    a, b, eta, rho, err = target_pair(m, s, target, eta_max)
    B = whiten(m, sigma)
    mesh = WIDE_MESH if family == "wide" else LOCAL_MESH
    vals = [integral(a, b, p, sigma, B, R, step) for R, step in mesh]
    ref = vals[-1]
    checks = ("chi_f", "chi_r")
    mesh_err = max(abs(v[k] / ref[k] - 1) for v in vals[:-1] for k in checks)
    mass = max(abs(ref[k] - 1) for k in ("mass_p", "mass_q"))
    sep0 = minsep(a)
    sep1 = minsep(b)
    sep = min(sep0, sep1)
    db = float(np.max(abs(cf(a, p, sigma, bank(m)) - cf(b, p, sigma, bank(m)))))
    if not (mesh_err < 1e-4 and mass < 1e-8 and ref["chi_f"] > 0 and ref["chi_r"] > 0):
        raise RuntimeError((family, m, s, target, setting, mesh_err, mass, ref))
    return dict(
        family=family,
        m=m,
        setting=setting,
        fraction=fraction,
        s=s,
        eta=eta,
        target_rho=target,
        rho_X=rho,
        delta_ref=sep0,
        delta_prime=sep1,
        delta_pair=sep,
        delta_b=db,
        **ref,
        N45=0.405 / ref["chi_f"],
        chi_mixed_norm=ref["chi_f"] / (eta**2 * s ** (2 * m)),
        chi_geometry_norm=ref["chi_f"] / (rho**2 * sep0 ** (2 * (m - 1))),
        moment_residual=err,
        mesh_rel=mesh_err,
        mass_error=mass,
    )


def fit_all(rows):
    out = []
    for m in C["m"]:
        for setting in C["settings"]:
            sub = [
                r
                for r in rows
                if r["family"] == "factorial"
                and r["m"] == m
                and r["setting"] == setting
                and r["s"] <= 0.13
            ]
            X = np.array([[1, np.log(r["rho_X"]), np.log(r["delta_ref"])] for r in sub])
            y = np.log([r["chi_f"] for r in sub])
            coef = np.linalg.lstsq(X, y, rcond=None)[0]
            pred = X @ coef
            XR = np.array([[1, np.log(r["eta"]), np.log(r["s"])] for r in sub])
            c2 = np.linalg.lstsq(XR, y, rcond=None)[0]
            yr = np.log([r["chi_r"] for r in sub])
            c3 = np.linalg.lstsq(X, yr, rcond=None)[0]
            out.append(
                dict(
                    m=m,
                    setting=setting,
                    n=len(sub),
                    rho_exp=coef[1],
                    delta_exp=coef[2],
                    eta_exp=c2[1],
                    s_exp=c2[2],
                    rho_exp_reverse=c3[1],
                    delta_exp_reverse=c3[2],
                    r2=1 - np.sum((y - pred) ** 2) / np.sum((y - y.mean()) ** 2),
                    max_log_residual=np.max(abs(y - pred)),
                    min_delta_ratio=min(r["delta_pair"] / r["delta_ref"] for r in sub),
                    norm_max_min=max(r["chi_geometry_norm"] for r in sub)
                    / min(r["chi_geometry_norm"] for r in sub),
                )
            )
    return out


def run(results: Path):
    rows = []
    for m in C["m"]:
        h, _ = h_coeff(m)
        eta_max = float(C["eta"][str(m)])
        cap = distance(0.06 * h, 0.06 * shifted(m, eta_max / 2))
        for setting, (p, sigma) in C["settings"].items():
            for s in S_LOCAL:
                for frac in RES_FRACTIONS:
                    rows.append(
                        evaluate(
                            "factorial",
                            m,
                            s,
                            frac * cap,
                            eta_max,
                            setting,
                            p,
                            np.array(sigma),
                            frac,
                        )
                    )
            print("factorial", m, setting, "completed", len(rows), flush=True)
            table(results, "separation_study_partial", rows)
    h, _ = h_coeff(5)
    eta_max = float(C["eta"]["5"])
    target = distance(0.1 * h, 0.1 * shifted(5, eta_max))
    p, sigma = C["settings"]["baseline"]
    for s in S_WIDE:
        rows.append(evaluate("wide", 5, s, target, eta_max, "baseline", p, np.array(sigma), 1.0))
    table(results, "separation_study", rows)
    table(results, "separation_fits", fit_all(rows))
    (results / "separation_study_partial.csv").unlink(missing_ok=True)
    print(
        "completed",
        len(rows),
        "max mesh",
        max(r["mesh_rel"] for r in rows),
        "max moment residual",
        max(r["moment_residual"] for r in rows),
        flush=True,
    )
