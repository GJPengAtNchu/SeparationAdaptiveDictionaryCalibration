from pathlib import Path

from .model import C, arrays, bank, cf, distance, fit, mp, np, roots, subset_cf, table


@mp.workdps(80)
def mp_matched(m, s, p, cov, k):
    lmax = 2 * 2**m - 1
    i, radial_index = divmod(k, lmax)
    t = mp.mpf(i + 1) / (2 * m * (m + 1) + 2)
    scale = mp.sqrt(2 * mp.mpf(str(C["c"])) * (radial_index + 1) / (1 + t * t))
    p, s = mp.mpf(str(p)), mp.mpf(str(s))
    noise = mp.exp(-(scale**2) * (cov[0][0] + 2 * t * cov[0][1] + t * t * cov[1][1]) / 2)

    def value(h):
        return noise * mp.fprod(
            1 - p + p * mp.exp(-((scale * (mp.cos(s * x) + t * mp.sin(s * x))) ** 2) / 2)
            for x in h
        )

    return float(abs(value(roots(m)[0]) - value(roots(m)[1])))


@mp.workdps(80)
def run(results: Path):
    rows, ledger, fits = [], [], []
    for m in C["m"]:
        h, hp = arrays(m)
        original, alt, res, mom, gap = roots(m)
        ledger.append(
            dict(
                m=m,
                eta=C["eta"][str(m)],
                h=" ".join(mp.nstr(x, 80) for x in original),
                hp=" ".join(mp.nstr(x, 80) for x in alt),
                residual=str(res),
                moment_error=str(mom),
                cross_gap=str(gap),
            )
        )
        w = bank(m)
        for setting, (p, sigma) in C["settings"].items():
            sep = np.arange(m) * np.pi / m
            for s in C["s"]:
                paths = {
                    "matched": (h * s, hp * s),
                    "separated": (sep, sep + np.eye(m)[0] * s),
                    "exact_split": (h * 0, h * s),
                    "near_split": (0.035 * h, (0.035 + s) * h),
                }
                for path, (a, b) in paths.items():
                    f, g = cf(a, p, sigma, w), cf(b, p, sigma, w)
                    idx = int(np.argmax(abs(f - g)))
                    delta = abs(f[idx] - g[idx])
                    err = max(
                        np.max(abs(f - subset_cf(a, p, sigma, w))),
                        np.max(abs(g - subset_cf(b, p, sigma, w))),
                    )
                    assert err < 3e-14
                    reference = mp_matched(m, s, p, sigma, idx) if path == "matched" else None
                    rho = distance(a, b)
                    ok = delta > C["feature_floor"] and (
                        reference is None or abs(reference / delta - 1) < 0.005
                    )
                    rows.append(
                        dict(
                            m=m,
                            setting=setting,
                            path=path,
                            s=s,
                            J=len(w),
                            rho=rho,
                            delta=delta,
                            sensitivity=rho / delta if delta else np.inf,
                            peak_index=idx,
                            subset_check=err,
                            mp_peak=reference,
                            accepted=int(ok),
                            fit=int(ok and s <= C["fit_s_max"]),
                        )
                    )
            for path in paths:
                selected = [
                    r
                    for r in rows
                    if r["m"] == m and r["setting"] == setting and r["path"] == path and r["fit"]
                ]
                x = [r["s"] for r in selected]
                fits.append(
                    dict(
                        m=m,
                        setting=setting,
                        path=path,
                        n=len(x),
                        rho_slope=fit(x, [r["rho"] for r in selected]),
                        feature_slope=fit(x, [r["delta"] for r in selected]),
                    )
                )
    table(results, "roots", ledger)
    table(results, "population", rows)
    table(results, "population_fits", fits)
    print(
        "Population rows", len(rows), "rejected", sum(1 - r["accepted"] for r in rows), flush=True
    )
