"""Build the controlled-separation figure from recorded study results."""
import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from . import plot_style as style



def load(results: Path):
    with (results / "separation_study.csv").open() as f:
        return list(csv.DictReader(f))


@plt.rc_context(style.STYLE)
def draw(results: Path, output: Path):
    rows = load(results)
    fig, ax = style.panels("Fixed recovery distance", r"Sample-size lower bound")
    for i, m in enumerate(range(2, 6)):
        group = [r for r in rows if r["family"] == "factorial" and
                 r["setting"] == "baseline" and int(r["m"]) == m and float(r["s"]) <= .13]
        for frac in (.25, .5, 1.0):
            z = sorted([r for r in group if float(r["fraction"]) == frac],
                       key=lambda r: float(r["s"]))
            ds = np.array([float(r["delta_ref"]) for r in z])
            cs = np.array([float(r["chi_f"]) for r in z])
            # Each of the three traces has its own fixed recovery distance.
            x, y = ds / ds[0], cs / cs[0]
            kwargs = style.series(i)
            kwargs.update(lw=1.05, alpha=.8, markersize=3.8)
            ax[0].plot(x, y, label=rf"$m={m}$" if frac == .25 else None, **kwargs)
        xx = np.geomspace(1, max(x), 80)
        ax[0].plot(xx, xx**(2*(m-1)), color=style.COLORS[i],
                   linestyle=(0, (3.2, 2.7)), lw=.85, zorder=1.75)
    ax[0].set_xlabel(r"Reference separation $\Delta_X/\Delta_{X,0}$")
    ax[0].set_ylabel(r"Divergence ratio $\chi^2/\chi^2_0$")
    ax[0].set_xticks([1, 1.25, 1.5, 1.75, 2], ["1", "1.25", "1.5", "1.75", "2"])
    ax[0].set_ylim(.68, 770)
    style.decade_ticks(ax[0], (0, 1, 2))
    ax[0].legend(loc="upper left")

    wide = sorted([r for r in rows if r["family"] == "wide"], key=lambda r: float(r["s"]))
    x = np.array([float(r["delta_pair"]) for r in wide])
    y = np.array([float(r["N45"]) for r in wide])
    ax[1].plot(x, y, **style.series(3))
    ax[1].set_xlabel("Smaller internal separation")
    ax[1].set_ylabel(r"Threshold $N_{0.45}$")
    ax[1].set_xticks([.05, .1, .2, .4, .8], ["0.05", "0.1", "0.2", "0.4", "0.8"])
    style.decade_ticks(ax[1], range(5, 12, 2))
    ax[1].set_ylim(3.7e4, 9.8e11)
    ax[1].annotate(r"$3.44\times10^{11}$", (x[0], y[0]), xytext=(9, -2),
                   textcoords="offset points", va="center", fontsize=10)
    ax[1].annotate(r"$7.61\times10^4$", (x[-1], y[-1]), xytext=(-29, 0),
                   textcoords="offset points", va="center", ha="right", fontsize=10,
                   arrowprops={"arrowstyle": "-", "color": style.INK, "lw": .7})
    style.export(output, fig, "separation_scaling")
