"""Worst-case experiment of P021 (Figure fig:worst).

Handicap-Transfer with K = 2 Bernoulli arms of means 1/2 and 1/2 - gap, T = 50000. The source gives its means exactly
(infinite sizes). For a drift V the source means are the most misleading ones: 1/2 - V for the best arm and
1/2 - gap + V for the other one. Over this family, R_T(V) is the maximum of the regret over the gaps and the drifts <= V.

Baselines, at the same level log T: KL-UCB [CGMMS13], which ignores the source, and KL-UCB-Transfer [PMRM26] with the
drift bound 0.05. They are coded as b = 0 and b = 1.

Usage: python3 worst_case.py         -> worst_case.txt and fig_worst.pdf (about two minutes, 4 cores)
       python3 worst_case.py --plot  -> the figure from worst_case.txt
"""
import math
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

SEED = 20270101
T = 50000
RUNS = 200
BS = (.5, .65, .75)
BOUND = .05
GAPS = np.logspace(math.log10(.002), math.log10(.49), 14)
DRIFTS = np.concatenate([[0.], np.logspace(-3, math.log10(.5), 11)])
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "worst_case.txt")
LG = math.log(T)
N0 = int(LG ** 2)


def table(z):
    """tab[n, s]: index of KL-UCB at the level z for n <= N0 observations of sum s (Bernoulli), by bisection."""
    n, s = np.meshgrid(np.arange(N0 + 1), np.arange(N0 + 1), indexing="ij")
    with np.errstate(divide="ignore", invalid="ignore"):
        p = np.clip(s / np.maximum(n, 1), 0, 1)
        lo, hi = p.copy(), np.ones_like(p)
        for _ in range(50):
            q = (lo + hi) / 2
            d = np.where(p > 0, p * np.log(p / q), 0) + np.where(p < 1, (1 - p) * np.log((1 - p) / (1 - q)), 0)
            ok = n * d <= z
            lo, hi = np.where(ok, q, lo), np.where(ok, hi, q)
    return lo


def bound(tab, z, n, s):
    small = n <= N0
    return np.where(small, tab[np.where(small, n, 0), np.where(small, s, 0)], s / n + np.sqrt(z / (2 * n)))


def run(b):
    """Mean regret and standard error by drift and gap."""
    rng = np.random.default_rng([SEED, int(100 * b)])
    z1, z2, h = LG, (1 - b) * LG, T ** (b - 1)
    t1, t2 = table(z1), table(z2)
    if b == 0:                                           # KL-UCB: the source is ignored
        def index(n, s, src):
            return bound(t1, z1, n, s)
    elif b == 1:                                         # KL-UCB-Transfer with the drift bound BOUND
        def index(n, s, src):
            return np.minimum(bound(t1, z1, n, s), src + BOUND)
    else:                                                # Handicap-Transfer
        def index(n, s, src):
            return np.maximum(np.minimum(bound(t1, z1, n, s), src), bound(t2, z2, n, s) - h)
    v, g = [x.ravel() for x in np.broadcast_arrays(DRIFTS[:, None, None], GAPS[None, :, None] * np.ones((1, 1, RUNS)))]
    m = len(g)
    mu = np.stack([np.full(m, .5), .5 - g])
    src = np.clip(np.stack([.5 - v, .5 - g + v]), 0, 1)
    n = np.ones((2, m), int)
    s = (rng.random((2, m)) < mu).astype(int)
    ind = index(n, s, src)
    j = np.arange(m)
    for _ in range(2, T):
        a = (ind[1] > ind[0]).astype(int)
        x = rng.random(m) < mu[a, j]
        nn, ss = n[a, j] + 1, s[a, j] + x
        n[a, j], s[a, j] = nn, ss
        ind[a, j] = index(nn, ss, src[a, j])
    r = (n[1] * g).reshape(len(DRIFTS), len(GAPS), RUNS)
    return b, r.mean(-1), r.std(-1, ddof=1) / math.sqrt(RUNS)


def simulate():
    t0 = time.time()
    with Pool(4) as pool:
        out = pool.map(run, (0, 1) + BS, chunksize=1)
    with open(OUT, "w") as f:
        f.write("# b drift gap mean_regret std_error (T = %d, %d runs, seed %d); b = 0: KL-UCB, b = 1: KL-UCB-Transfer\n" % (T, RUNS, SEED))
        for b, m, e in out:
            for i, v in enumerate(DRIFTS):
                for k, g in enumerate(GAPS):
                    f.write("%g %.5f %.5f %.2f %.2f\n" % (b, v, g, m[i, k], e[i, k]))
    print("simulation: %.0f s" % (time.time() - t0))


def plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 8, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.edgecolor": "#898781", "xtick.color": "#52514e", "ytick.color": "#52514e",
                         "axes.grid": True, "grid.color": "#e1e0d9", "grid.linewidth": .5, "pdf.fonttype": 42,
                         "legend.frameon": False, "axes.axisbelow": True})
    d = np.loadtxt(OUT)
    fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.15))
    for b, co, ls in zip((0, 1) + BS, ("#eb6834", "#008300", "#84b9f3", "#1b64be", "#0e3d7e"), ("-", ":", "-", "--", "-.")):
        e = d[d[:, 0] == b]
        m, se = e[:, 3].reshape(len(DRIFTS), len(GAPS)), e[:, 4].reshape(len(DRIFTS), len(GAPS))
        flat = [int(np.argmax(m[:i + 1])) for i in range(len(DRIFTS))]              # drift and gap of the largest mean
        worst, band = m.ravel()[flat], 2 * se.ravel()[flat]
        v = np.concatenate([[DRIFTS[1] / 2], DRIFTS[1:]])
        label = {0: "KL-UCB", 1: "KL-UCB-Transfer"}.get(b, "$b=%g$" % b)
        ax[0].plot(v, worst, ls, color=co, lw=1.6, label=label)
        ax[0].fill_between(v, worst - band, worst + band, color=co, alpha=.25, lw=0)
        print("%s: R(0) = %.0f (%.0f), R(1/2) = %.0f (%.0f), product/T = %.1f"
              % (label, worst[0], band[0], worst[-1], band[-1], worst[0] * worst[-1] / T))
        if b in (0, 1):
            continue
        w = np.linspace(0, 1, 400)
        ax[1].plot(w, np.maximum(1 - b, np.minimum(b, 1 - w)), ls, color=co, lw=1.6, label="$b=%g$" % b)
    ax[0].set_xscale("log")
    ax[0].set_yscale("log")
    ax[0].set_xlabel("largest drift $V$")
    ax[0].set_ylabel("worst regret")
    ax[0].set_title("simulation, $T=50\\,000$", fontsize=8.5, loc="left")
    ax[1].set_xlabel(r"$v$, for a drift $V=T^{-v}$")
    ax[1].invert_xaxis()
    ax[1].set_ylabel("exponent of the worst regret")
    ax[1].set_title("theory, $T\\to\\infty$", fontsize=8.5, loc="left")
    ax[0].set_ylim(bottom=2)
    ax[0].legend(fontsize=6.5, loc="upper left", ncol=2)
    ax[1].legend(fontsize=7, loc="upper left")
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig_worst.pdf"))


if __name__ == "__main__":
    if "--plot" not in sys.argv:
        simulate()
    plot()
