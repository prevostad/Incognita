"""Checks for thm:bandit-source: a source collected by KL-UCB, two Bernoulli arms, nu' = (0.35, 0.45).

1. Exponent of a trusted bound L = 0.1 (mu_(2) = 0.5, y = 0.4) if the size were the typical one, by cor:logsize.
2. Frequency of {N'_1(T) >= B c log T}, c log T being the typical size: the theorem says that it is T^{-o(1)}
   (here a power of log T), and not a power of T.

Run: python3 check_bandit_source.py   (about 30 seconds on four cores; prints to check_bandit_source.txt)
"""
import math
import multiprocessing
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
M1, M2, Y = 0.35, 0.45, 0.40
GRID = [1000, 3000, 10000, 30000]


def kl(p, q):
    return p * np.log(p / q) + (1 - p) * np.log((1 - p) / (1 - q))


def index(mean, n, level):
    m = np.clip(mean, 1e-12, 1 - 1e-12)
    lo, hi = mean.copy(), np.ones_like(mean)
    for _ in range(18):
        mid = (lo + hi) / 2
        ok = n * kl(m, np.clip(mid, 1e-12, 1 - 1e-12)) <= level
        lo, hi = np.where(ok, mid, lo), np.where(ok, hi, mid)
    return lo


def sizes(seed, runs=1500):
    """N'_1 at the times of the grid, for independent runs of KL-UCB."""
    rng = np.random.default_rng([7, seed])
    n, s, out = np.zeros((runs, 2)), np.zeros((runs, 2)), []
    rows, mu = np.arange(runs), np.array([M1, M2])
    for t in range(GRID[-1]):
        a = np.full(runs, t) if t < 2 else index(s / n, n, math.log(t)).argmax(axis=1)
        y = rng.random(runs) < mu[a]
        n[rows, a] += 1
        s[rows, a] += y
        if t + 1 in GRID:
            out.append(n[:, 0].copy())
    return np.array(out)


def main():
    c = 1 / kl(M1, M2)
    lo, hi = 1e-12, M1
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if kl(mid, Y) > 1 / c else (lo, mid)
    lines = [f"typical size c log T with c = {c:.2f}; linear regret from c = {1 / kl(M1, Y):.1f} on",
             f"exponent at this deterministic size (cor:logsize, second case): {1 - c * kl(lo, M1):.3f}"]
    with multiprocessing.Pool(min(4, os.cpu_count() or 1)) as pool:
        n = np.concatenate(pool.map(sizes, range(4)), axis=1)
    for i, t in enumerate(GRID):
        typical = c * math.log(t)
        lines.append(f"T={t}: mean size / (c log T) = {n[i].mean() / typical:.2f}; frequency of a size above "
                     + ", ".join(f"{b:g} log T: {(n[i] >= b * math.log(t)).mean():.4f}" for b in (50, 100, 189)))
    with open(os.path.join(HERE, "check_bandit_source.txt"), "w") as fh:
        fh.write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
