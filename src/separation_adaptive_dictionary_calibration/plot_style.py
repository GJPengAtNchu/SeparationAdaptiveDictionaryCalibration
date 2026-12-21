"""Shared rendering settings for Figures 1 through 5."""
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib.ticker import NullLocator, NullFormatter

INK = "#24313B"
COLORS = ["#0072B2", "#D55E00", "#008465", "#8252A1"]
MARKERS = ["o", "s", "^", "D"]
STYLE = {
    "font.family": "DejaVu Sans", "font.size": 9.5, "mathtext.fontset": "stix",
    "text.color": INK, "axes.labelcolor": INK, "axes.edgecolor": INK,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.labelsize": 10.5, "axes.labelpad": 3.0, "axes.linewidth": 0.8,
    "axes.axisbelow": True, "axes.grid": True, "grid.color": "#DCE3E7",
    "grid.linewidth": 0.55, "xtick.color": INK, "ytick.color": INK,
    "xtick.labelsize": 9.0, "ytick.labelsize": 9.5,
    "xtick.major.pad": 2.5, "ytick.major.pad": 2.0,
    "xtick.major.size": 3, "ytick.major.size": 3,
    "legend.fontsize": 9.25, "legend.frameon": True, "legend.framealpha": 1.,
    "legend.facecolor": "white", "legend.edgecolor": "none", "legend.fancybox": False,
    "legend.handlelength": 1.6, "legend.handletextpad": 0.5,
    "legend.borderaxespad": 0.20, "legend.borderpad": 0.22,
    "legend.labelspacing": 0.24, "legend.columnspacing": 1.1,
    "pdf.fonttype": 42, "ps.fonttype": 42, "pdf.use14corefonts": False
}


def panels(left, right):
    fig, ax = plt.subplots(1, 2, figsize=(6.4, 2.85))
    # Keep the same physical sizes and panel alignment across figures.
    fig.subplots_adjust(left=.117, right=.985, bottom=.196, top=.856, wspace=.41)
    for a, letter, title in zip(ax, ("a", "b"), (left, right)):
        a.set_xscale("log")
        a.set_yscale("log")
        a.set_title(f"({letter}) {title}", fontsize=10.25,
                    fontweight="semibold", loc="left", pad=8)
        for axis in (a.xaxis, a.yaxis):
            axis.set_minor_locator(NullLocator())
            axis.set_minor_formatter(NullFormatter())
    return fig, ax


def angular_scale(a):
    a.set_xlim(.022, .455)
    ticks = (.025, .05, .1, .2, .4)
    a.set_xticks(ticks, [str(t) for t in ticks])
    a.set_xlabel(r"Angular scale $s$")


def decade_ticks(a, powers):
    a.set_yticks([10.**k for k in powers], [rf"$10^{{{k}}}$" for k in powers])


def series(i):
    # Distinct shapes plus filled/open marks keep printed curves identifiable.
    return dict(color=COLORS[i], lw=1.4, marker=MARKERS[i], markersize=4.2,
                markerfacecolor="white" if i in (1, 2) else COLORS[i],
                markeredgewidth=1.0 if i in (1, 2) else .55)


def export(directory: Path, fig, name):
    directory.mkdir(parents=True, exist_ok=True)
    fig.savefig(directory / (name + ".pdf"), metadata={"CreationDate": None})
    fig.savefig(directory / (name + ".png"), dpi=250)
    plt.close(fig)
