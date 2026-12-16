"""Rebuild processed tables and vector figures from saved numerical results."""

import csv
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

from .model import C, np


def read(results: Path, name):
    with (results / (name + ".csv")).open(encoding="utf8") as f:
        return list(csv.DictReader(f))


def col(rows, k):
    return np.array([float(r[k]) for r in rows])


def pick(data, **kwargs):
    return [r for r in data if all(r[k] == str(v) for k, v in kwargs.items())]


colors = ["#24658b", "#b45a1d", "#35805c", "#87467b"]
markers = ["o", "s", "^", "D"]


def save(output: Path, fig, name):
    output.mkdir(exist_ok=True, parents=True)
    for ext in ["pdf", "png"]:
        fig.savefig(output / (name + "." + ext), dpi=200, bbox_inches="tight")
    plt.close(fig)


def make_plots(results: Path, output: Path):
    pop, raw = read(results, "population"), read(results, "raw")
    plt.rcParams.update(
        {
            "font.family": "DejaVu Serif",
            "font.size": 9,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "pdf.fonttype": 42,
            "legend.frameon": False,
        }
    )
    fig, ax = plt.subplots(1, 2, figsize=(8, 3.1), layout="constrained")
    for m, c, mk in zip(C["m"], colors, markers):
        r = pick(pop, m=m, setting="baseline", path="matched")
        ax[0].loglog(col(r, "s"), col(r, "delta"), color=c, marker=mk, ms=4, label=f"m = {m}")
    for path, label, c, mk in zip(
        ["separated", "near_split", "exact_split", "matched"],
        ["Separated", "Near split", "Exact split", "Matched pair"],
        colors,
        markers,
    ):
        r = pick(pop, m=5, setting="baseline", path=path)
        ax[1].loglog(col(r, "s"), col(r, "sensitivity"), color=c, marker=mk, ms=4, label=label)
    for a, lab in zip(ax, [r"$\|b-b^\prime\|_\infty$", r"$\rho_X/\|b-b^\prime\|_\infty$"]):
        a.set(xlabel="Angular scale s", ylabel=lab)
        a.legend(fontsize=8)
    ax[0].set_title("Moment-matched pairs")
    ax[1].set_title("Local secant sensitivity, m = 5")
    save(output, fig, "population")
    fig, ax = plt.subplots(1, 2, figsize=(8, 3.1), layout="constrained")
    for m, c, mk in zip(C["m"], colors, markers):
        r = pick(raw, m=m, setting="baseline")
        for a, k in zip(ax, ["chi_f", "chi_normalized"]):
            a.loglog(col(r, "s"), col(r, k), marker=mk, color=c, ms=4, label=f"m = {m}")
    ax[0].set(ylabel=r"Forward Pearson $\chi^2$", xlabel="Angular scale s")
    ax[1].set(ylabel=r"$\chi^2/s^{2m}$", xlabel="Angular scale s")
    ax[0].legend()
    ax[1].axvspan(0.025, 0.1, color=".85", alpha=0.45, zorder=-1, label="Fixed fit window")
    ax[1].legend(fontsize=8)
    save(output, fig, "raw_scaling")
    fig, ax = plt.subplots(1, 2, figsize=(8.2, 3.1), layout="constrained")
    envelope = read(results, "resolution")
    for m, c, mk in zip(C["m"], colors, markers):
        r = pick(raw, m=m, setting="baseline")
        ax[0].loglog(col(r, "rho"), col(r, "N45"), color=c, marker=mk, ms=4, label=f"m = {m}")
        z = pick(envelope, m=m, setting="baseline")
        N, d = col(z, "N"), col(z, "diagnostic")
        ax[1].loglog(N[d > 0], d[d > 0], color=c)
    ax[0].set(xlabel=r"Dictionary separation $\rho_X$", ylabel=r"Sample scale $N_{0.45}$")
    ax[1].set(xlabel="Number of observations", ylabel="Expected diameter diagnostic")
    ax[0].legend(fontsize=8)
    ax[0].set_title("Two-point diagnostic")
    ax[1].set_title("Envelope over seven measured pairs")
    save(output, fig, "resolution")
