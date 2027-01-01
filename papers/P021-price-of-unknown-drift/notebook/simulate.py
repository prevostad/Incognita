"""Numerical experiments of P021 (section sec:examples, Figures fig:single, fig:several, fig:theory).

K = 2 Bernoulli arms. On Bernoulli data every empirical law is carried by {0,1}, and the least
divergence from Ber(p) to a law on [0,1] of mean at least mu is kl(p, mu) for mu >= p (0 below p),
so every index is computed exactly, up to the bisection tolerance.

Targets: nu = (Ber .7, Ber .5). Drift bound L = .1 for every arm and source.
Instances (source means of arm 1, arm 2)
  GOOD1 : one source, (.65, .45), 1000 samples per arm: the drifts are below L.
  BAD1  : one source, (.35, .45), 1000 samples per arm: the best arm drifts by .35 > L.
  GOOD3 : three sources, all (.65, .45), 100 samples per arm and source.
  BAD3  : three sources, two (.65, .45) with 100 samples per arm, and one (.35, .45) with 1000.

Learners (t = rounds already played, t >= K; counts and means after round t)
  klucb   : KL-UCB (Cappe et al. 2013; here with the level of PMRM26), N kl(mean, mu) <= ln t + ln ln t (ln ln t := 0 for t < 3).
  kltr    : KL-UCB-Transfer (Prevost et al. 2026, Algorithm 1 and Section 8 for several sources), same level.
  minucb  : MIN-UCB (Cheung and Lyu 2024, Algorithm 1), V = L, delta_t = 1/(2 K t^2), radii times 1/2
            because rewards in [0,1] are 1/2-sub-Gaussian (the paper assumes 1-sub-Gaussian). One source only.
  rob:b   : Robust-Transfer with the count profile b_0 = 0, b_1 = b (one source).
  robq:q  : Robust-Transfer with the count profile b_j = 0 for j <= q and 1 for j > q (three sources).
Robust-Transfer is run exactly as in the theorems (level ln t).

Usage: python3 simulate.py         -> simulate.txt, then the figures (about 10 minutes, 4 cores)
       python3 simulate.py --only BAD3 -> reruns one instance, keeps the other rows (about 5 minutes)
       python3 simulate.py --plot  -> the figures from simulate.txt
"""
import math
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

SEED = 20270101
T = 50000
RUNS = 400
IT = 22
MU = np.array([.7, .5])
L = .1
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "simulate.txt")
REC = np.unique(np.round(np.logspace(1, math.log10(T), 40)).astype(int))
INST = {
    "GOOD1": (np.array([[.65], [.45]]), 1000),
    "BAD1": (np.array([[.35], [.45]]), 1000),
    "GOOD3": (np.array([[.65, .65, .65], [.45, .45, .45]]), 100),
    "BAD3": (np.array([[.65, .65, .35], [.45, .45, .45]]), np.array([100, 100, 1000])),
}
JOBS = [(i, l) for i in ("GOOD1", "BAD1") for l in ("klucb", "kltr", "minucb", "rob:0.5", "rob:0.75")] + \
       [(i, l) for i in ("GOOD3", "BAD3") for l in ("klucb", "kltr", "robq:1", "robq:2")]


def klplus(p, q):
    """kl(p, q) for q >= p, and 0 for q < p (p, q in [0,1])."""
    q = np.minimum(np.maximum(q, 1e-12), 1 - 1e-12)
    a = p * np.log(np.maximum(p, 1e-300) / q)
    b = (1 - p) * np.log(np.maximum(1 - p, 1e-300) / (1 - q))
    return np.where(q > p, a + b, 0.0)


def index(n, m, ns, ms, levels):
    """max over q of sup{mu : n kl(m,mu) + trim_q(mu) <= levels[q]}, trim_q = sum of the M-q smallest
    source terms ns kl(ms, (mu-L)_+). levels[q] = None skips q."""
    best = np.zeros(n.shape)
    M = ms.shape[-1]
    for q, lev in enumerate(levels):
        if lev is None:
            continue
        lo, hi = np.zeros(n.shape), np.ones(n.shape)
        for _ in range(IT):
            mid = (lo + hi) / 2
            c = n * klplus(m, mid)
            if q < M:
                src = ns * klplus(ms, np.maximum(mid - L, 0)[..., None])
                if q > 0:
                    src = np.sort(src, axis=-1)[..., :M - q]
                c = c + src.sum(-1)
            ok = c <= lev
            lo, hi = np.where(ok, mid, lo), np.where(ok, hi, mid)
        best = np.maximum(best, lo)
    return best


def run(job):
    inst, learner = job
    means, ns = INST[inst]
    rng = np.random.default_rng([SEED, sorted(INST).index(inst), RUNS])
    K, M = means.shape
    ms = rng.binomial(ns, means, size=(RUNS, K, M)) / ns
    rng = np.random.default_rng([SEED, JOBS.index(job), 7])
    n, s = np.zeros((RUNS, K)), np.zeros((RUNS, K))
    rows = np.arange(RUNS)
    res, k = [], 0
    for t in range(T):
        if t < K:
            a = np.full(RUNS, t)
        else:
            m = s / n
            lt = math.log(t)
            dt = lt + (math.log(lt) if t >= 3 else 0.0)
            if learner == "klucb":
                u = index(n, m, ns, ms, [None] * M + [dt])
            elif learner == "kltr":
                u = index(n, m, ns, ms, [dt])
            elif learner == "minucb":
                lg = math.log(2 * t * 2 * K * t * t)
                u1 = m + .5 * np.sqrt(2 * lg / n)
                p = ms[..., 0]
                u2 = (s + ns * p) / (n + ns) + .5 * np.sqrt(2 * lg / (n + ns)) + ns * L / (n + ns)
                u = np.minimum(u1, u2)
            elif learner.startswith("rob:"):
                u = index(n, m, ns, ms, [lt, (1 - float(learner[4:])) * lt])
            else:
                u = index(n, m, ns, ms, [lt] * (int(learner[5:]) + 1))
            a = np.argmax(u + 1e-9 * rng.random(u.shape), axis=1)
        x = rng.random(RUNS) < MU[a]
        n[rows, a] += 1
        s[rows, a] += x
        if t + 1 == REC[k]:
            r = n[:, 1] * (MU[0] - MU[1])
            res.append((t + 1, r.mean(), r.std(ddof=1) / math.sqrt(RUNS), np.median(r), np.quantile(r, .95)))
            k += 1
    return job, res


def simulate(only=None):
    t0 = time.time()
    kept = [x for x in open(OUT) if x[0] != "#" and x.split()[0] != only] if only else []
    with Pool(4) as pool:
        out = pool.map(run, [j for j in JOBS if only in (None, j[0])], chunksize=1)
    with open(OUT, "w") as f:
        f.write("# instance learner t mean_regret std_error median q95 (%d runs, seed %d)\n" % (RUNS, SEED))
        f.writelines(kept)
        for (i, l), res in out:
            for r in res:
                f.write("%s %s %d %.3f %.3f %.3f %.3f\n" % ((i, l) + r))
    print("simulation: %.0f s" % (time.time() - t0))


def kl(p, q):
    return p * math.log(p / q) + (1 - p) * math.log((1 - p) / (1 - q)) if 0 < p else -math.log(1 - q)


def plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 8, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.edgecolor": "#898781", "xtick.color": "#52514e", "ytick.color": "#52514e",
                         "axes.grid": True, "grid.color": "#e1e0d9", "grid.linewidth": .5, "pdf.fonttype": 42,
                         "legend.frameon": False, "axes.axisbelow": True})
    col = {"klucb": "#257de0", "kltr": "#f47230", "minucb": "#00b894", "rob:0.5": "#f2a600",
           "rob:0.75": "#ee7fac", "robq:1": "#f2a600", "robq:2": "#ee7fac"}
    sty = {"klucb": "-", "kltr": "--", "minucb": ":", "rob:0.5": "-", "rob:0.75": "-.", "robq:1": "-", "robq:2": "-."}
    name = {"klucb": "KL-UCB", "kltr": "KL-UCB-Transfer", "minucb": "MIN-UCB",
            "rob:0.5": r"Robust-Transfer, $b=1/2$", "rob:0.75": r"Robust-Transfer, $b=3/4$",
            "robq:1": r"Robust-Transfer, $q=1$", "robq:2": r"Robust-Transfer, $q=2$"}
    data = {}
    for line in open(OUT):
        if line[0] != "#":
            w = line.split()
            data.setdefault((w[0], w[1]), []).append([float(x) for x in w[2:]])
    data = {k: np.array(v) for k, v in data.items()}

    def panel(ax, inst, learners, title):
        for l in learners:
            d = data[(inst, l)]
            ax.plot(d[:, 0], d[:, 1], sty[l], color=col[l], lw=1.6, label=name[l])
            ax.fill_between(d[:, 0], np.maximum(d[:, 1] - 2 * d[:, 2], .05), d[:, 1] + 2 * d[:, 2], color=col[l], alpha=.18, lw=0)
        ax.set_xscale("log")
        ax.set_title(title, fontsize=8.5, loc="left")
        ax.set_xlabel("round $t$")

    for fig_name, insts, learners in (
            ("fig_single.pdf", (("GOOD1", "source within its bound"), ("BAD1", "best arm beyond its bound")),
             ("klucb", "kltr", "minucb", "rob:0.5", "rob:0.75")),
            ("fig_several.pdf", (("GOOD3", "three sources within their bounds"), ("BAD3", "one of three sources beyond its bound")),
             ("klucb", "kltr", "robq:1", "robq:2"))):
        fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.15))
        for a, (i, title) in zip(ax, insts):
            panel(a, i, learners, title)
        ax[1].set_yscale("log")
        ax[0].set_ylabel("regret")
        ax[0].set_ylim(top=1.5 * ax[0].get_ylim()[1])
        ax[1].set_ylabel("regret (log scale)")
        ax[0].legend(fontsize=7, loc="upper left")
        fig.tight_layout()
        fig.savefig(os.path.join(HERE, fig_name))
        plt.close(fig)

    fig, ax = plt.subplots(1, 3, figsize=(7.2, 2.2))
    K2, Kp = kl(.5, .7), kl(.45, .6)
    c = np.linspace(0, 30, 400)
    blues = ["#84b9f3", "#338ced", "#1b64be", "#0e3d7e"]
    for b, co, ls in zip((0, .5, .75, 1), blues, ("-", "--", "-.", "-")):
        ax[0].plot(c, np.maximum(1 - b, 1 - c * Kp) / K2, ls, color=co, lw=1.6, label="$b=%g$" % b)
    ax[0].set_xlabel(r"source size over $\log T$")
    ax[0].set_ylabel(r"pulls of arm 2 over $\log T$")
    ax[0].legend(fontsize=7)
    ax[0].set_title("gain: good source", fontsize=8, loc="left")
    b = np.linspace(0, 1, 300)
    for mu2, co, ls in zip((.69, .6, .5, .3), blues[::-1], ("-", "--", "-.", "-")):
        p = np.linspace(1e-9, mu2 - 1e-3, 4000)
        k = lambda q: p * np.log(p / q) + (1 - p) * np.log((1 - p) / (1 - q))
        r = (k(.7) / k(mu2)).min()
        ax[1].plot(b, np.maximum(0, 1 - (1 - b) * r), ls, color=co, lw=1.6, label=r"$\mu_2=%g$" % mu2)
    ax[1].set_xlabel("fraction $b$ of the exploration saved")
    ax[1].set_ylabel("regret exponent")
    ax[1].legend(fontsize=7)
    ax[1].set_title("price: large bad source", fontsize=8, loc="left")
    # exponent of thm:logsize: sup over u and P' = Ber(p); profile 0 up to L and b beyond, mu_2 = .5, mu'_1 = .35
    y, mp, r = .5 - L, .35, math.log(.3) / math.log(.5)
    p = np.linspace(1e-9, .5, 1501)
    kk = lambda q: p * np.log(p / q) + (1 - p) * np.log((1 - p) / (1 - q))
    ky, km = np.where(p < y, kk(y), 0), kk(mp)
    u = np.linspace(0, 1, 401)[:, None]
    c = np.linspace(.5, 300, 120)
    for b, co, ls in zip((.5, .75, 1), blues[1:], ("--", "-.", "-")):
        g = [(u - r * np.maximum(np.maximum(u * (1 - b), u - x * ky), 0) - x * km).max() for x in c]
        ax[2].plot(c, g, ls, color=co, lw=1.6, label="$b=%g$" % b)
    ax[2].set_xlabel(r"source size over $\log T$")
    ax[2].set_ylabel("regret exponent")
    ax[2].legend(fontsize=7, loc=(.48, .6))
    ax[2].set_title("price: logarithmic source", fontsize=8, loc="left")
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig_theory.pdf"))


if __name__ == "__main__":
    if "--plot" not in sys.argv:
        simulate(sys.argv[sys.argv.index("--only") + 1] if "--only" in sys.argv else None)
    plot()
