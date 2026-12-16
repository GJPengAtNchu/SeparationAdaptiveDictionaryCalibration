"""Build the controlled-separation figure from recorded study results."""

import csv
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def load(results: Path):
    with (results / "separation_study.csv").open() as f:
        return list(csv.DictReader(f))


def scientific(value: float) -> str:
    mantissa, exponent = f"{value:.2e}".split("e")
    return rf"${mantissa}\times10^{{{int(exponent)}}}$"


def draw(results: Path, out: Path):
    rows = load(results)
    plt.rcParams.update(
        {
            "font.size": 9,
            "axes.labelsize": 9,
            "legend.fontsize": 8,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
        }
    )
    fig, ax = plt.subplots(1, 2, figsize=(7.15, 3.0), constrained_layout=True)
    colors = ["#1f77b4", "#d97706", "#2a8a6f", "#7c4b9b"]
    markers = ["o", "s", "^", "D"]
    for m, col, mk in zip(range(2, 6), colors, markers):
        group = [
            r
            for r in rows
            if r["family"] == "factorial"
            and r["setting"] == "baseline"
            and int(r["m"]) == m
            and float(r["s"]) <= 0.13
        ]
        for i, frac in enumerate((0.25, 0.5, 1.0)):
            z = sorted(
                [r for r in group if float(r["fraction"]) == frac], key=lambda r: float(r["s"])
            )
            ds = np.array([float(r["delta_ref"]) for r in z])
            cs = np.array([float(r["chi_f"]) for r in z])
            # rho is held exactly fixed within each curve; normalization removes nuisance prefactors.
            x = ds / ds[0]
            y = cs / cs[0]
            ax[0].loglog(
                x,
                y,
                marker=mk,
                markersize=3.5,
                color=col,
                linewidth=1,
                alpha=0.7,
                label=rf"$m={m}$" if i == 0 else None,
            )
        xx = np.geomspace(1, max(x), 80)
        ax[0].loglog(xx, xx ** (2 * (m - 1)), ls="--", color=col, lw=1)
    ax[0].set(
        xlabel=r"Reference separation ratio $\Delta_X/\Delta_{X,0}$",
        ylabel=r"Divergence ratio $\chi^2/\chi^2_0$",
        title="(a) Fixed resolution, local scales",
    )
    ax[0].legend(loc="upper left", frameon=False, ncol=1)
    ax[0].set_xticks([1, 1.5, 2])
    ax[0].set_xticklabels(["1", "1.5", "2"])
    ax[0].minorticks_off()
    ax[0].grid(True, which="major", alpha=0.18)
    z = sorted([r for r in rows if r["family"] == "wide"], key=lambda r: float(r["s"]))
    x = np.array([float(r["delta_pair"]) for r in z])
    y = np.array([float(r["N45"]) for r in z])
    ax[1].loglog(x, y, "o-", markersize=4, color="#235d88", lw=1.5)
    ax[1].set(
        xlabel="Minimum factor separation across pair",
        ylabel=r"Numerical sample scale $N_{0.45}$",
        title=r"(b) Wider separation sweep, $m=5$",
    )
    ax[1].grid(True, which="major", alpha=0.18)
    ax[1].annotate(
        scientific(y[0]), (x[0], y[0]), xytext=(12, -5), textcoords="offset points", fontsize=8
    )
    ax[1].annotate(
        scientific(y[-1]),
        (x[-1], y[-1]),
        xytext=(0.97, 0.22),
        ha="right",
        textcoords="axes fraction",
        fontsize=8,
        arrowprops={"arrowstyle": "-", "color": "#666666", "lw": 0.6},
    )
    ax[1].set_xticks([0.05, 0.1, 0.2, 0.4, 0.8])
    ax[1].set_xticklabels(["0.05", "0.1", "0.2", "0.4", "0.8"])
    ax[1].minorticks_off()
    out.mkdir(exist_ok=True, parents=True)
    fig.savefig(out / "separation_scaling.pdf")
    fig.savefig(out / "separation_scaling.png", dpi=220)
    plt.close(fig)
