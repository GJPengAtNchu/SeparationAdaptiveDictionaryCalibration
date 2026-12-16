"""Independent 60-digit Gaussian evaluation on the same quadrature mesh.
Checks five local (size, setting) pairs at minimum divergence and the wide endpoint.
This tests arithmetic, not a certified integral or tail bound.
"""

import csv
import itertools
from pathlib import Path

import mpmath as mp
import numpy as np

from .model import C, table, whiten
from .raw import integral
from .separation_study import h_coeff, shifted


def exact_angles(m, s, eta):
    h = [-1 + mp.mpf(2) * j / (m - 1) for j in range(m)]
    c = [mp.mpf(1)]
    for x in h:
        c = [a - b * x for a, b in zip(c + [0], [0] + c)]
    c[-1] += eta
    hp = sorted(mp.polyroots(c, maxsteps=500, extraprec=60))
    assert max(abs(mp.polyval(c, x)) for x in hp) < mp.mpf("1e-50")
    assert max(abs(sum(x**k for x in h) - sum(x**k for x in hp)) for k in range(1, m)) < mp.mpf(
        "1e-50"
    )
    return [s * x for x in h], [s * x for x in hp]


def grid_density(a, p, sigma, B, R, step):
    n = int(mp.nint(2 * R / step)) + 1
    density = [[mp.mpf(0) for i in range(n)] for j in range(n)]
    ray = [mp.matrix([mp.cos(x), mp.sin(x)]) for x in a]
    for bits in itertools.product((0, 1), repeat=len(a)):
        K = sigma.copy()
        for bit, r in zip(bits, ray):
            if bit:
                K += r * r.T
        K = B * K * B.T
        det = mp.det(K)
        inv = K**-1
        A, D, E = inv[0, 0], inv[0, 1], inv[1, 1]
        weight = p ** sum(bits) * (1 - p) ** (len(a) - sum(bits))
        norm = weight / (2 * mp.pi * mp.sqrt(det))
        accel = mp.exp(-A * step**2)
        for j, row in enumerate(density):
            x, y = -R, -R + step * j
            val = norm * mp.exp(-(A * x * x + 2 * D * x * y + E * y * y) / 2)
            ratio = mp.exp(-A * (x * step + step**2 / 2) - D * y * step)
            for i in range(n):
                row[i] += val
                val *= ratio
                ratio *= accel
    return density


def run(results: Path):
    with (results / "separation_study.csv").open(encoding="utf8") as f:
        rows = list(csv.DictReader(f))
    # preselected challenging cases, one at each m, baseline or difficult noise,
    # plus the wide m=5 endpoint on a slightly coarser common mesh.
    selected = []
    for m, setting in [
        (2, "baseline"),
        (3, "correlated"),
        (4, "baseline"),
        (5, "high_noise"),
        (5, "baseline"),
    ]:
        selected.append(
            min(
                [
                    r
                    for r in rows
                    if r["family"] == "factorial" and int(r["m"]) == m and r["setting"] == setting
                ],
                key=lambda r: float(r["chi_f"]),
            )
        )
    selected.append(max([r for r in rows if r["family"] == "wide"], key=lambda r: float(r["s"])))
    out = []
    with mp.workdps(60):
        for row in selected:
            m = int(row["m"])
            setting = row["setting"]
            p, sigma = C["settings"][setting]
            sf = float(row["s"])
            ef = float(row["eta"])
            s = mp.mpf(row["s"])
            eta = mp.mpf(row["eta"])
            pp = mp.mpf(str(p))
            S = mp.matrix([[mp.mpf(str(x)) for x in rr] for rr in sigma])
            W = S + mp.matrix([[m, 0], [0, 0]])
            # closed-form square root of 2x2 SPD matrix
            rt = mp.sqrt(mp.det(W))
            B = mp.sqrt(W[0, 0] + W[1, 1] + 2 * rt) * (W + rt * mp.eye(2)) ** -1
            # same mesh for independent double calculation and MP calculation
            R, step = (16, mp.mpf(".25")) if row["family"] == "wide" else (10, mp.mpf(".2"))
            a, b = exact_angles(m, s, eta)
            f, g = [grid_density(x, pp, S, B, R, step) for x in (a, b)]
            cf, cr, massp, massq = [mp.mpf(0) for _ in range(4)]
            for j, (fr, gr) in enumerate(zip(f, g)):
                for i, (x, y) in enumerate(zip(fr, gr)):
                    w = (
                        step**2
                        * (mp.mpf(".5") if i in (0, len(fr) - 1) else 1)
                        * (mp.mpf(".5") if j in (0, len(f) - 1) else 1)
                    )
                    cf += w * (x - y) ** 2 / y
                    cr += w * (x - y) ** 2 / x
                    massp += w * x
                    massq += w * y
            h, _ = h_coeff(m)
            hp = shifted(m, ef)
            v = integral(
                sf * h, sf * hp, p, np.array(sigma), whiten(m, np.array(sigma)), R, float(step)
            )
            record = dict(
                family=row["family"],
                m=m,
                setting=setting,
                s=sf,
                eta=ef,
                R=R,
                step=float(step),
                dps=60,
                chi_f_mp=mp.nstr(cf, 40),
                chi_r_mp=mp.nstr(cr, 40),
                chi_f_double=v["chi_f"],
                chi_r_double=v["chi_r"],
                relative_forward=float(abs(mp.mpf(v["chi_f"]) / cf - 1)),
                relative_reverse=float(abs(mp.mpf(v["chi_r"]) / cr - 1)),
                mass_error_mp=float(max(abs(massp - 1), abs(massq - 1))),
            )
            out.append(record)
            print(record, flush=True)
            table(results, "separation_precision", out)
