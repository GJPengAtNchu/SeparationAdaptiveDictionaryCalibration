import numpy as np
from scipy.stats import multivariate_normal

from separation_adaptive_dictionary_calibration.model import C, arrays, mixture, whiten
from separation_adaptive_dictionary_calibration.raw import integral, logpdf, metrics


def test_density_and_integrals():
    for m in C["m"]:
        a, b = arrays(m)
        p, sigma = C["settings"]["correlated"]
        B = whiten(m, sigma)
        pts = np.array([[0.0, 0.0], [-0.37, 1.3], [2.3, -0.8], [-5.0, -0.25]])
        wt, K = mixture(0.1 * a, p, sigma)
        oracle = sum(w * multivariate_normal.pdf(pts, cov=B @ k @ B.T) for w, k in zip(wt, K))
        assert np.allclose(
            np.exp(logpdf(0.1 * a, p, sigma, B, pts[:, 0], pts[:, 1])), oracle, rtol=2e-13, atol=0
        )
        v = integral(0.15 * a, 0.15 * b, p, sigma, B, 10, 0.16)
        assert max(abs(v[k] - 1) for k in ("mass_p", "mass_q")) < 1e-12
        assert 0 < v["kl_f"] <= v["chi_f"] and 0 < v["h2"] < v["kl_r"]
        same = integral(a, a, p, sigma, B, 8, 0.25)
        assert all(same[k] == 0 for k in metrics)
