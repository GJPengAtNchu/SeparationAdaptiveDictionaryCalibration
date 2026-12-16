import itertools
from functools import lru_cache
from math import pi
from pathlib import Path

from .model import (
    C,
    arrays,
    distance,
    fit,
    mixture,
    mp,
    np,
    roots,
    table,
    whiten,
)

metrics = ("chi_f", "chi_r", "kl_f", "kl_r", "h2")


@lru_cache(None)
def grid(R, step):
    n = round(2 * R / step)
    z = np.linspace(-R, R, n + 1)
    w = np.full(n + 1, 2 * R / n)
    w[[0, -1]] /= 2
    return z[:, None], z[None, :], w[:, None] * w[None, :]


def logpdf(a, p, sigma, B, x, y):
    weight, K = mixture(a, p, sigma)
    K = B @ K @ B.T
    inv = np.linalg.inv(K)
    logc = np.log(weight / (2 * pi)) - 0.5 * np.linalg.slogdet(K)[1]
    out = np.full(np.broadcast_shapes(x.shape, y.shape), -np.inf)
    for c, A in zip(logc, inv):
        component = c - 0.5 * A[0, 0] * x**2 - A[0, 1] * x * y - 0.5 * A[1, 1] * y**2
        np.logaddexp(out, component, out=out)
    return out


def centered_kl(d):
    # e^d d - (e^d - 1); analytic series avoids subtracting the linear term.
    direct = np.exp(d) * d - np.expm1(d)
    poly = d * d * (0.5 + d * (1 / 3 + d * (1 / 8 + d * (1 / 30 + d / 144))))
    return np.where(abs(d) < 0.002, poly, direct)


def integral(a, b, p, sigma, B, R, step):
    x, y, w = grid(R, step)
    f, g = (logpdf(angles, p, sigma, B, x, y) for angles in (a, b))
    d = f - g
    wp, wq = w * np.exp(f), w * np.exp(g)
    out = dict(
        chi_f=np.sum(wq * np.expm1(d) ** 2),
        chi_r=np.sum(wp * np.expm1(-d) ** 2),
        kl_f=np.sum(wq * centered_kl(d)),
        kl_r=np.sum(wp * centered_kl(-d)),
        h2=0.5 * np.sum(wq * np.expm1(0.5 * d) ** 2),
        mass_p=wp.sum(),
        mass_q=wq.sum(),
    )
    return out


def mp_grid_density(h, s, p, R, step):
    # Direct MP Gaussian evaluation, independent of the float log mixture.
    # For fixed y and equally spaced x, successive ratios form a geometric series.
    m = len(h)
    half = mp.mpf(".5")
    wx, wy = mp.sqrt(half + m), mp.sqrt(half)
    ray = [(mp.cos(s * u), mp.sin(s * u)) for u in h]
    n = int(2 * R / step) + 1
    density = [[mp.mpf(0) for i in range(n)] for j in range(n)]
    for bits in itertools.product([0, 1], repeat=m):
        xx, xy, yy = half, mp.mpf(0), half
        for bit, (cx, sy) in zip(bits, ray):
            xx += bit * cx**2
            xy += bit * cx * sy
            yy += bit * sy**2
        xx, xy, yy = xx / wx**2, xy / (wx * wy), yy / wy**2
        det = xx * yy - xy**2
        A, B, D = yy / det, -xy / det, xx / det
        k = sum(bits)
        norm = p**k * (1 - p) ** (m - k) / (2 * mp.pi * mp.sqrt(det))
        accel = mp.exp(-A * step**2)
        for j, row in enumerate(density):
            x, y = -R, -R + step * j
            val = norm * mp.exp(-(A * x * x + 2 * B * x * y + D * y * y) / 2)
            ratio = mp.exp(-A * (x * step + step**2 / 2) - B * y * step)
            for i in range(n):
                row[i] += val
                val *= ratio
                ratio *= accel
    return density


def mp_check(m):
    cfg = C["mp_raw"]
    with mp.workdps(cfg["dps"]):
        s, p = mp.mpf(str(cfg["s"])), mp.mpf(".3")
        R, step = cfg["extent"], mp.mpf(str(cfg["spacing"]))
        f, g = (mp_grid_density(h, s, p, R, step) for h in roots(m)[:2])
        vals = [mp.mpf(0)] * 5
        for j, (u, v) in enumerate(zip(f, g)):
            for i, (a, b) in enumerate(zip(u, v)):
                w = (
                    step**2
                    * (0.5 if j in (0, len(f) - 1) else 1)
                    * (0.5 if i in (0, len(u) - 1) else 1)
                )
                d = a - b
                terms = [
                    d * d / b,
                    d * d / a,
                    a * mp.log(a / b) - d,
                    b * mp.log(b / a) + d,
                    (mp.sqrt(a) - mp.sqrt(b)) ** 2 / 2,
                ]
                for k, t in enumerate(terms):
                    vals[k] += w * t
        return dict(zip(metrics, map(float, vals)))


def run(results: Path):
    rows, meshes, checks, fits, curves = [], [], [], [], []
    for m in C["m"]:
        h, hp = arrays(m)
        reference = mp_check(m)
        for setting, (p, sigma) in C["settings"].items():
            B = whiten(m, sigma)
            for s in C["s"]:
                a, b = s * h, s * hp
                vals = []
                for R, step in C["raw_mesh"]:
                    v = integral(a, b, p, sigma, B, R, step)
                    meshes.append(dict(m=m, setting=setting, s=s, R=R, step=step, **v))
                    vals.append(v)
                ref = vals[-1]
                err = max(abs(v[k] / ref[k] - 1) for v in vals[:-1] for k in metrics)
                tail = max(abs(vals[0][k] / vals[1][k] - 1) for k in metrics)
                mass = max(abs(ref[k] - 1) for k in ("mass_p", "mass_q"))
                mp_err = None
                if setting == "baseline" and s == C["mp_raw"]["s"]:
                    for k in metrics:
                        checks.append(
                            dict(
                                m=m,
                                s=s,
                                quantity=k,
                                dps=C["mp_raw"]["dps"],
                                reference=reference[k],
                                same_mesh=vals[1][k],
                                finest=ref[k],
                                relative=abs(vals[1][k] / reference[k] - 1),
                            )
                        )
                    mp_err = max(r["relative"] for r in checks if r["m"] == m)
                ok = (
                    err <= C["mesh_relative_limit"]
                    and mass < 1e-9
                    and (mp_err is None or mp_err < C["mp_raw"]["relative_limit"])
                )
                rho = distance(a, b)
                rows.append(
                    dict(
                        m=m,
                        setting=setting,
                        s=s,
                        rho=rho,
                        snr=p * m / np.trace(sigma),
                        **ref,
                        mesh_rel=err,
                        box_rel=tail,
                        mp_rel=mp_err,
                        accepted=int(ok),
                        fit=int(ok and s <= C["fit_s_max"]),
                        chi_normalized=ref["chi_f"] / s ** (2 * m),
                        N45=0.405 / ref["chi_f"],
                        Nzero=1.62 / ref["chi_f"],
                    )
                )
            group = [r for r in rows if r["m"] == m and r["setting"] == setting]
            selected = [r for r in group if r["fit"]]
            fits.append(
                dict(
                    m=m,
                    setting=setting,
                    n=len(selected),
                    **{
                        k: fit([r["s"] for r in selected], [r[k] for r in selected])
                        for k in metrics
                    },
                )
            )
            for N in np.logspace(1, 32, 125):
                options = [
                    (r["rho"] * max(0.9 - np.sqrt(N * r["chi_f"] / 2), 0), r["s"])
                    for r in group
                    if r["accepted"]
                ]
                bound, s_best = max(options, default=(float("nan"), float("nan")))
                curves.append(dict(m=m, setting=setting, N=N, diagnostic=bound, s_best=s_best))
        print(
            "Raw completed m",
            m,
            "MP worst discrepancy",
            max(r["relative"] for r in checks if r["m"] == m),
            flush=True,
        )
        for name, data in [
            ("raw_mesh", meshes),
            ("raw", rows),
            ("raw_mp", checks),
            ("raw_fits", fits),
            ("resolution", curves),
        ]:
            table(results, name, data)
