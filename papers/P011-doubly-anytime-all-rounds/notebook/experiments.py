"""Numerical experiments of P011 (Section "Numerical experiments" of paper.tex).

Not refereed: a script of the notebook of P011. It runs, on an imposed grid with x_l -> 3/2, the
algorithm HY of P000 (default parameters) and two published index policies whose statistics are
frozen at the last batch end (IMED, Honda and Takemura 2015; kl-UCB, Cappe et al. 2013), records
the mean count of the sub-optimal arm at every round of a logarithmic set of checkpoints, and draws
the figure notebook/fig1_all_rounds.pdf: the ratio E[N_a(t)] / log t at all rounds, against the
two levels x / K_inf and x^2 / K_inf.

The implementations of the three algorithms and of K_inf are those of the notebook of P000
(papers/P000-hy-unknown-imposed-grid/notebook/experiments.py), imported unchanged.

Reproduce (about 10 minutes on one core):
    python3 experiments.py            # simulations, then the figure
    python3 experiments.py --figure   # the figure only, from results/profile.csv
"""

import argparse
import csv
import importlib.util
import math
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
P000 = os.path.join(HERE, "..", "..", "P000-hy-unknown-imposed-grid", "notebook", "experiments.py")
spec = importlib.util.spec_from_file_location("p000_experiments", P000)
p0 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p0)

T = 200_000        # horizon
R = 200            # runs
SEED = 20261214
X = 1.5            # limit of the ratios
MEANS = [0.8, 0.5]  # Bernoulli instance; arm 1 is sub-optimal
RESULTS = os.path.join(HERE, "results")


def grid():
    """t_1 = 8, t_{l+1} = ceil(t_l^{3/2}): the eventually exact grid of the paper with x = 3/2."""
    ends = [8]
    while True:
        nxt = math.ceil(ends[-1] ** X)
        if nxt > 10 ** 8:
            break
        ends.append(nxt)
    return ends


def checkpoints():
    pts = set(np.unique(np.round(np.logspace(math.log10(2), math.log10(T), 400)).astype(int)))
    return sorted(int(p) for p in pts if 2 <= p <= T)


def simulate(alg_cls, ends, atoms, probs, seed):
    """Counts of the sub-optimal arm at the checkpoints, one row per run (arm labels permuted)."""
    rng = np.random.default_rng(seed)
    K = probs.shape[0]
    means = probs @ atoms
    perm = np.argsort(rng.random((R, K)), axis=1)
    probs_r = probs[perm]
    sub = np.argmin(means[perm], axis=1)                     # label of the sub-optimal arm
    alg = alg_cls(K, atoms, rng, ends)
    N = np.zeros((R, K), dtype=np.int64)
    Nobs = np.zeros_like(N)
    C = np.zeros((R, K, len(atoms)), dtype=np.int64)
    rows = np.arange(R)
    pts = checkpoints()
    pset = set(pts)
    ends_set = set(e for e in ends if e <= T)
    seen, rec = [], []
    for t in range(1, T + 1):
        a = alg.act(t, N)
        N[rows, a] += 1
        if t in pset:
            rec.append(N[rows, sub].copy())
        if t in ends_set:
            C += rng.multinomial(N - Nobs, probs_r)
            Nobs = N.copy()
            seen.append(t)
            alg.end_batch(len(seen), list(seen), N.copy(), C.copy())
    return np.array(pts), np.array(rec, dtype=float)       # rec: (len(pts), R)


ALGOS = [p0.HY, p0.IMEDFrozen, p0.KLUCBFrozen]


def run():
    os.makedirs(RESULTS, exist_ok=True)
    atoms, probs = p0.bernoulli(MEANS)
    ends = grid()
    cols = {}
    for i, alg in enumerate(ALGOS):
        pts, rec = simulate(alg, ends, atoms, probs, [SEED, i])
        cols[alg.name] = rec
        print(alg.name, "mean count at T:", rec[-1].mean(), flush=True)
    with open(os.path.join(RESULTS, "profile.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        head = ["t"]
        for name in cols:
            head += [f"{name}|mean", f"{name}|lo", f"{name}|hi"]
        w.writerow(head)
        for j, t in enumerate(pts):
            row = [int(t)]
            for rec in cols.values():
                v = rec[j]
                m, se = v.mean(), v.std(ddof=1) / math.sqrt(len(v))
                row += [f"{m:.3f}", f"{m - 1.96 * se:.3f}", f"{m + 1.96 * se:.3f}"]
            w.writerow(row)
    kinf = p0.kl_bern(np.array(MEANS[1]), np.array(MEANS[0])).item()
    with open(os.path.join(RESULTS, "log.txt"), "w") as fh:
        fh.write(f"T = {T}, R = {R}, seed {SEED}, means {MEANS}, x = {X}\n")
        fh.write(f"grid ends <= T: {[e for e in ends if e <= T]}; next end {min(e for e in ends if e > T)}\n")
        fh.write(f"K_inf(nu_a, m*) = kl(0.5, 0.8) = {kinf:.6f}\n")


def figure():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    with open(os.path.join(RESULTS, "profile.csv")) as fh:
        rows = list(csv.reader(fh))
    head, data = rows[0], np.array(rows[1:], dtype=float)
    t = data[:, 0]
    kinf = p0.kl_bern(np.array(MEANS[1]), np.array(MEANS[0])).item()
    ends = [e for e in grid() if e <= T]
    fig, ax = plt.subplots(figsize=(7.0, 3.8))
    styles = ["-", "--", ":"]
    for k, name in enumerate(a.name for a in ALGOS):
        j = head.index(f"{name}|mean")
        m, lo, hi = data[:, j], data[:, j + 1], data[:, j + 2]
        ax.plot(t, m / np.log(t), styles[k], color="C%d" % k, label=name)
        ax.fill_between(t, lo / np.log(t), hi / np.log(t), color="C%d" % k, alpha=0.2)
    ax.axhline(X / kinf, color="k", lw=0.8)
    ax.axhline(X * X / kinf, color="k", lw=0.8, ls="-.")
    ax.text(t[0] * 1.1, X / kinf * 1.03, r"$x/\mathcal{K}_{\inf}$", fontsize=9)
    ax.text(t[0] * 1.1, X * X / kinf * 1.03, r"$x^2/\mathcal{K}_{\inf}$", fontsize=9)
    for e in ends:
        ax.axvline(e, color="grey", lw=0.6, ls=":")
    ax.set_xscale("log")
    ax.set_xlim(10, T)
    ax.set_ylim(0, 1.5 * X * X / kinf)
    ax.set_xlabel("round $t$ (dotted verticals: batch ends)")
    ax.set_ylabel(r"$\mathbb{E}[N_a(t)]/\log t$")
    ax.legend(fontsize=8, loc="upper right")
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig1_all_rounds.pdf"))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--figure", action="store_true")
    args = ap.parse_args()
    if not args.figure:
        run()
    figure()
