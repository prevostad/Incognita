"""Trusted structure: the learner Track-and-Reject on four Bernoulli scenarios, three arms, no side information.

Scenario 0 is the truth; scenario 1 is the only alternative inside the trusted set H = {0, 1};
scenarios 2 and 3 are outside H. Requirement: beta = 0 on H and beta = b outside.
Compared with KL-UCB and Thompson sampling, which ignore the scenarios.

Run: python3 structured.py   (one to two minutes on four cores; writes structured.txt and fig_structured.pdf)
Every task has its own seed, so the output does not depend on the number of cores.
"""
import functools
import math
import multiprocessing
import os

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ.setdefault(name, "1")

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
MU = np.array([[0.5, 0.4, 0.3],     # truth, arm 1 best
               [0.5, 0.7, 0.3],     # in H, arm 2 best
               [0.5, 0.55, 0.3],    # outside H, arm 2 best
               [0.5, 0.4, 0.6]])    # outside H, arm 3 best
IN_H = np.array([True, True, False, False])
S, K = MU.shape
BEST = MU.argmax(axis=1)
BS, LEVELS = [0.0, 0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875], [4, 8, 32, 128]
GRID = [int(round(10 ** (1.5 + 0.5 * i))) for i in range(7)]
CHUNKS = 2      # the 300 runs of a baseline are cut in two tasks


def kl(p, q):
    return p * np.log(p / q) + (1 - p) * np.log((1 - p) / (1 - q))


D = np.array([[kl(MU[i], MU[j]) for j in range(S)] for i in range(S)])  # D[i, j, k]
GAP = MU.max(axis=1, keepdims=True) - MU


@functools.lru_cache(maxsize=None)
def programme(i, b):
    """Solution of the programme of scenario i for log T = 1, without side information."""
    beta = np.where(IN_H, 0.0, b)
    arms = [k for k in range(K) if k != BEST[i]]
    alt = [j for j in range(S) if D[i, j, BEST[i]] < 1e-15 and BEST[j] != BEST[i]]
    x = np.zeros(K)
    if alt:
        res = linprog([GAP[i, k] for k in arms], A_ub=[[-D[i, j, k] for k in arms] for j in alt],
                      b_ub=[-(1 - beta[j]) for j in alt], method="highs")
        x[arms] = res.x
    return x


def value(i, b):
    return float(GAP[i] @ programme(i, b))


def run(truth, b, log_t, rng):
    """One run of Track-and-Reject; returns the pulls of the exploration and the arm of the commitment."""
    horizon = math.exp(log_t)
    beta = np.where(IN_H, 0.0, b)
    llr1, llr0 = np.log(MU), np.log(1 - MU)
    lik, active = np.zeros(S), np.ones(S, bool)
    n, s = np.zeros(K), 0
    while n.sum() < horizon:
        active &= lik.max() - lik <= (1 - beta) * log_t
        arms = set(BEST[active])
        if len(arms) <= 1:
            return n, (arms.pop() if arms else 0)
        s += 1
        if n.min() < math.sqrt(s):
            k = int(n.argmin())
        else:
            i = int(lik.argmax())
            x = programme(i, b) * log_t
            low = [k for k in range(K) if k != BEST[i] and n[k] < x[k]]
            if low:
                k = low[0]
            else:
                j = next(j for j in range(S) if active[j] and BEST[j] != BEST[i])
                k = BEST[i] if D[i, j, BEST[i]] > 1e-15 else BEST[j]
        y = rng.random() < MU[truth, k]
        lik += llr1[:, k] if y else llr0[:, k]
        n[k] += 1
    return n, None


def regret(truth, b, log_t, runs, rng):
    out, wrong = np.zeros(runs), 0
    for r in range(runs):
        n, k = run(truth, b, log_t, rng)
        out[r] = GAP[truth] @ n
        if k is not None:
            out[r] += max(math.exp(log_t) - n.sum(), 0) * GAP[truth, k]
            wrong += k != BEST[truth]
    return out, wrong / runs


def klucb_index(mean, n, level):
    lo, hi = mean.copy(), np.ones_like(mean)
    m = np.clip(mean, 1e-12, 1 - 1e-12)
    for _ in range(20):
        mid = (lo + hi) / 2
        ok = n * kl(m, np.clip(mid, 1e-12, 1 - 1e-12)) <= level
        lo, hi = np.where(ok, mid, lo), np.where(ok, hi, mid)
    return lo


def baseline(name, truth, horizon, runs, rng, grid):
    """Pseudo-regret of each run of KL-UCB or Thompson sampling at the horizons of the grid."""
    n, s = np.zeros((runs, K)), np.zeros((runs, K))
    rows, curve = np.arange(runs), []
    for t in range(horizon):
        if t < K:
            a = np.full(runs, t)
        elif name == "KL-UCB":
            a = klucb_index(s / n, n, math.log(t)).argmax(axis=1)
        else:
            a = rng.beta(1 + s, 1 + n - s).argmax(axis=1)
        y = rng.random(runs) < MU[truth, a]
        n[rows, a] += 1
        s[rows, a] += y
        if t + 1 in grid:
            curve.append(n @ GAP[truth])
    return np.array(curve)


def work(task):
    """One independent task, with a seed made from its position in the list."""
    index, kind, args = task
    rng = np.random.default_rng([20270101, index])
    if kind == "track":
        truth, b, log_t, runs = args
        out, wrong = regret(truth, b, log_t, runs, rng)
        return out.mean(), 2 * out.std() / math.sqrt(runs), wrong
    name, truth = args[:2]
    return baseline(name, truth, GRID[-1], 300 // CHUNKS, rng, set(GRID))


def main():
    jobs = [("base", (name, truth, c)) for name in ("KL-UCB", "Thompson") for truth in (0, 2) for c in range(CHUNKS)]
    jobs += [("track", (0, b, e * math.log(10), 300)) for e in reversed(LEVELS) for b in BS]
    jobs += [("track", (truth, b, math.log(h), runs)) for b in (0.0, 0.5, 0.75)
             for truth, runs in ((0, 1000), (2, 4000)) for h in GRID]
    with multiprocessing.Pool(min(4, os.cpu_count() or 1)) as pool:
        done = dict(zip(jobs, pool.map(work, [(i, kind, args) for i, (kind, args) in enumerate(jobs)], chunksize=1)))

    lines = ["value V_b of the truth: " + ", ".join(f"b={b}: {value(0, b):.3f}" for b in (0, .25, .5, .75, 1))]
    left = {}
    for e in LEVELS:
        log_t, pts = e * math.log(10), []
        for b in BS:
            m, w, wrong = done["track", (0, b, log_t, 300)]
            pts.append((m / log_t, w / log_t))
            lines.append(f"truth 0, T=1e{e}, b={b}: regret/log T = {pts[-1][0]:.3f} +- {pts[-1][1]:.3f}, "
                         f"V_b = {value(0, b):.3f}, wrong commitments {wrong:.4f}")
        left[e] = np.array(pts)
    mid, right = {}, {}
    for b in (0.0, 0.5, 0.75):
        for truth, store, runs in ((0, mid, 1000), (2, right, 4000)):
            pts = []
            for h in GRID:
                m, w, wrong = done["track", (truth, b, math.log(h), runs)]
                pts.append((m, w))
                lines.append(f"truth {truth}, T={h}, b={b}: regret {m:.2f} +- {w:.2f}, "
                             f"wrong commitments {wrong:.4f}, T^(b-1) = {h ** (b - 1):.4f}")
            store[b] = np.array(pts)
    base = {0: {}, 2: {}}
    for truth in base:
        for name in ("KL-UCB", "Thompson"):
            reg = np.concatenate([done["base", (name, truth, c)] for c in range(CHUNKS)], axis=1)
            c = np.stack([reg.mean(axis=1), 2 * reg.std(axis=1) / math.sqrt(reg.shape[1])], axis=1)
            base[truth][name] = c
            lines.append(f"truth {truth}, {name}: " + ", ".join(f"T={h}: {v:.2f} +- {w:.2f}" for h, (v, w) in zip(GRID, c)))

    fig, ax = plt.subplots(1, 3, figsize=(11, 3.3))
    fine = np.linspace(0, 1, 101)
    ax[0].plot(fine, [value(0, b) for b in fine], "k-", label="theory")
    for e in LEVELS:
        ax[0].errorbar(BS, left[e][:, 0], left[e][:, 1], fmt="o--", ms=3, lw=.8, label=f"$T=10^{{{e}}}$")
    ax[0].set(xlabel="$b$", ylabel="regret / $\\log T$", title="trusted set right")
    ax[0].legend(fontsize=7)
    for a, store, truth, title in ((ax[1], mid, 0, "trusted set right"), (ax[2], right, 2, "trusted set wrong")):
        for b, c in store.items():
            a.plot(GRID, c[:, 0], "o-", ms=3, label=f"Track-and-Reject, $b={b:g}$")
            a.fill_between(GRID, c[:, 0] - c[:, 1], c[:, 0] + c[:, 1], alpha=.25)
        for name, c in base[truth].items():
            a.plot(GRID, c[:, 0], "--", label=name)
            a.fill_between(GRID, c[:, 0] - c[:, 1], c[:, 0] + c[:, 1], alpha=.25)
        a.set(xscale="log", xlabel="$T$", ylabel="regret", title=title)
    ax[2].set_yscale("log")
    ax[1].legend(fontsize=7)
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig_structured.pdf"))
    with open(os.path.join(HERE, "structured.txt"), "w") as fh:
        fh.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
