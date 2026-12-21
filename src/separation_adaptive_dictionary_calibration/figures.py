"""Rebuild processed tables and vector figures from saved numerical results."""

import csv
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

from .model import C, np
from . import plot_style as style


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


@plt.rc_context(style.STYLE)
def journal_plots(pop, raw, output: Path):
    fig, ax = style.panels("Moment-matched pairs", r"Secant sensitivity, $m=5$")
    for i, m in enumerate(C["m"]):
        rows = pick(pop, m=m, setting="baseline", path="matched")
        ax[0].plot(col(rows, "s"), col(rows, "delta"), label=rf"$m={m}$", **style.series(i))
    paths = ["separated", "near_split", "exact_split", "matched"]
    labels = ["Separated", "Near split", "Exact split", "Matched pair"]
    for i, (path, label) in enumerate(zip(paths, labels)):
        rows = pick(pop, m=5, setting="baseline", path=path)
        ax[1].plot(col(rows, "s"), col(rows, "sensitivity"), label=label, **style.series(i))
    for a in ax:
        style.angular_scale(a)
    ax[0].set_ylim(1.1e-11, .022)
    ax[0].set_ylabel(r"Feature discrepancy $\delta_b$")
    style.decade_ticks(ax[0], range(-10, -1, 2))
    ax[0].legend(loc="lower right")
    ax[1].set_ylim(10, 2.5e8)
    ax[1].set_ylabel(r"Sensitivity $\rho_X/\delta_b$")
    style.decade_ticks(ax[1], range(1, 9))
    ax[1].legend(loc="upper right")
    style.export(output, fig, "population")

    fig, ax = style.panels("Pearson divergence", "Normalized divergence")
    for i, m in enumerate(C["m"]):
        rows = pick(raw, m=m, setting="baseline")
        for a, field in zip(ax, ("chi_f", "chi_normalized")):
            a.plot(col(rows, "s"), col(rows, field), label=rf"$m={m}$", **style.series(i))
    for a in ax:
        style.angular_scale(a)
    ax[0].set_ylabel(r"Forward divergence $\chi^2$")
    ax[0].set_ylim(1.8e-19, 7e-3)
    style.decade_ticks(ax[0], range(-18, -2, 3))
    ax[0].legend(loc="lower right")
    ax[1].set_ylabel(r"Normalized $\chi^2/s^{2m}$")
    ax[1].set_ylim(.0027, .145)
    ticks = (.003, .005, .01, .02, .05, .1)
    ax[1].set_yticks(ticks, [str(t) for t in ticks])
    ax[1].axvspan(.025, .1, color="#EBEFF2", linewidth=0, zorder=-1)
    ax[1].text(.05, .0039, "Fit window", ha="center", va="center", fontsize=9)
    style.export(output, fig, "raw_scaling")


def make_plots(results: Path, output: Path):
    pop, raw = read(results, "population"), read(results, "raw")
    journal_plots(pop, raw, output)
    # Keep the older diagnostic separate from the five paper figures.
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
    fig, ax = plt.subplots(1, 2, figsize=(8.2, 3.1), layout="constrained")
    envelope = read(results, "resolution")
    for m, c, mk in zip(C["m"], colors, markers):
        r = pick(raw, m=m, setting="baseline")
        ax[0].loglog(col(r, "rho"), col(r, "N45"), color=c, marker=mk, ms=4, label=f"m = {m}")
        z = pick(envelope, m=m, setting="baseline")
        N, d = col(z, "N"), col(z, "diagnostic")
        ax[1].loglog(N[d > 0], d[d > 0], color=c)
    ax[0].set(xlabel=r"Recovery distance $\rho_X$", ylabel=r"Sample scale $N_{0.45}$")
    ax[1].set(xlabel="Number of observations", ylabel="Expected diameter diagnostic")
    ax[0].legend(fontsize=8)
    ax[0].set_title("Two-point diagnostic")
    ax[1].set_title("Envelope over seven measured pairs")
    save(output, fig, "resolution")
