"""P015: the figures, from results.json (experiments.py). Writes fig_counts.pdf, fig_constant.pdf (and PNG
previews in the directory given as first argument, never committed)."""
import json
import pathlib
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = pathlib.Path(__file__).parent
R = json.loads((HERE / "results.json").read_text())
INK, MUTED, GRID = "#191919", "#666666", "#e4e4e4"
plt.rcParams.update({"font.size": 8.5, "axes.edgecolor": MUTED, "axes.labelcolor": INK, "text.color": INK,
                     "xtick.color": MUTED, "ytick.color": MUTED, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.6,
                     "axes.axisbelow": True, "lines.linewidth": 1.8, "lines.markersize": 5, "legend.frameon": False,
                     "pdf.fonttype": 42})
STYLE = {"NAP16": ("#257de0", "o", "-", r"NAP, $\beta=1.6$"), "NAP28": ("#f47230", "s", "-", r"NAP, $\beta=2.8$"),
         "TS": ("#00b894", "^", "--", "Thompson sampling"), "UCB": ("#f2a600", "D", "--", "UCB"),
         "BaSE": ("#8a5cc2", "v", ":", "BaSE (known horizon)")}


def save(fig, name):
    fig.savefig(HERE / f"{name}.pdf", bbox_inches="tight", metadata={"CreationDate": None})
    if len(sys.argv) > 1:
        fig.savefig(pathlib.Path(sys.argv[1]) / f"{name}.png", dpi=130, bbox_inches="tight")


def factor(x, b):
    return x ** 2 * (x + b) / (1 + b)


def band(ax, xs, d, style, scale=1.0):
    c, m, ls, lab = style
    y, h = np.array(d["mean"]) * scale, np.array(d["half"]) * scale
    ax.plot(xs, y, color=c, marker=m, ls=ls, label=lab, markeredgecolor="white", markeredgewidth=0.7)
    ax.fill_between(xs, y - h, y + h, color=c, alpha=0.25, lw=0)


def main():
    t = np.array(R["grid"], float)
    fig, axs = plt.subplots(1, 3, figsize=(7.4, 2.7), layout="constrained")
    for ax, gap in zip(axs[:2], (0.5, 0.2)):
        for k, st in STYLE.items():
            band(ax, t, R["curves"][f"{k}/{gap}"], st, gap)
        ax.set(xscale="log", yscale="log", xlabel="batch end (log scale)", title=f"gap {gap}")
    axs[0].set_ylabel("regret at the batch end")
    for k, st in STYLE.items():
        d = {q: [R["curves"][f"{k}/{g}"][q][-1] for g in R["gaps"]] for q in ("mean", "half")}
        c, m, ls, lab = st
        y, h = np.array(d["mean"]), np.array(d["half"])
        g = np.array(R["gaps"])
        axs[2].plot(g, y * g, color=c, marker=m, ls=ls, markeredgecolor="white", markeredgewidth=0.7)
        axs[2].fill_between(g, (y - h) * g, (y + h) * g, color=c, alpha=0.25, lw=0)
    axs[2].set(xscale="log", yscale="log", xlabel="gap (log scale)", title=f"last batch end, {R['grid'][-1]}")
    axs[2].set_xticks([0.05, 0.1, 0.2, 0.5, 1.0], ["0.05", "0.1", "0.2", "0.5", "1"])
    axs[2].minorticks_off()
    fig.legend(*axs[0].get_legend_handles_labels(), loc="outside lower center", ncol=5)
    save(fig, "fig_counts")

    fig, axs = plt.subplots(1, 2, figsize=(7.0, 2.7), layout="constrained")
    ax = axs[0]
    blues = {1.2: "#8fbdf0", 1.5: "#257de0", 2.0: "#0f4688"}
    for x, c in blues.items():
        b = np.geomspace(x, 40, 200)
        ax.plot(b, factor(x, b), color=c)
        ax.plot([x], [factor(x, x)], "o", color=c)
        ax.plot([1, 40], [x * x] * 2, color=MUTED, lw=0.9, ls=":")
        ax.annotate(f"$x={x:g}$", (b[60], factor(x, b[60])), xytext=(4, 5), textcoords="offset points")
    ax.set(xscale="log", xlabel=r"degree of uniformity $\beta$ (log scale)", ylabel="optimal factor")
    ax.set_ylim(1, None)
    ax.set_xticks([1, 2, 5, 10, 20, 40], ["1", "2", "5", "10", "20", "40"])
    ax.minorticks_off()
    ax = axs[1]
    x, om, L = R["x"], R["omega"], np.array(R["long_logt"])
    for b, k in ((1.6, "NAP16"), (2.8, "NAP28")):
        d = R["long"][str(b)]
        c, m, ls, lab = STYLE[k]
        ax.plot(L / np.log(10), np.array(d["q50"]) * 0.5 / L, color=c, marker=m, ls=ls, label=lab,
                markeredgecolor="white", markeredgewidth=0.7)
        ax.fill_between(L / np.log(10), np.array(d["q5"]) * 0.5 / L, np.array(d["q95"]) * 0.5 / L, color=c, alpha=0.2, lw=0)
        ax.axhline((1 + om) * factor(x, b), color=STYLE[k][0], lw=1.0, ls="--")
    ax.axhline(x * x, color=MUTED, lw=0.9, ls=":")
    ax.annotate(r"$x^2$", (1.0, x * x), xytext=(0, 3), textcoords="offset points", ha="left")
    ax.set(xscale="log", xlabel=r"$\log_{10}$ of the batch end (log scale)", ylabel="normalised count")
    ax.set_ylim(0, None)
    ax.legend(loc="upper right")
    save(fig, "fig_constant")


if __name__ == "__main__":
    main()
