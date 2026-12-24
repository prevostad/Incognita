"""P015: the simulations of Section "Numerical experiments". Writes results.json next to this file.

    python3 notebook/experiments.py        (about two minutes, at most 4 processes; numpy, scipy)

Setup: two Gaussian arms of variance 1, means 1/2 + gap/2 and 1/2 - gap/2 (gap <= 1), arm 1 is the bad one.
"""
import json
import multiprocessing
import pathlib
import time

import numpy as np

from algos import base, nap, power_grid, ts, ucb

OMEGA = 0.1
X = 1.4
SEED = 20261224
HERE = pathlib.Path(__file__).parent
RUNS = {"NAP16": 40000, "NAP28": 40000, "TS": 40000, "UCB": 40000, "BaSE": 40000}


def one(job):
    """One curve: learner number i on gap number j, with its own seed."""
    name, i, j, gap, grid = job
    rng = np.random.default_rng([SEED, i, j])
    f = {"NAP16": lambda *z: nap(*z, 1.6, OMEGA), "NAP28": lambda *z: nap(*z, 2.8, OMEGA), "TS": ts, "UCB": ucb,
         "BaSE": base}[name]
    return f"{name}/{gap}", summary(f(means(gap), grid, RUNS[name], rng))


def means(gap):
    return [0.5 + gap / 2, 0.5 - gap / 2]


def summary(counts):
    """Mean and half-width of a 95% normal confidence interval of the count of the bad arm, at each end."""
    c = counts[:, :, 1]
    return {"mean": c.mean(0).tolist(), "half": (1.96 * c.std(0, ddof=1) / np.sqrt(len(c))).tolist()}


def main():
    t0 = time.time()
    res = {"x": X, "omega": OMEGA, "seed": SEED}
    grid = power_grid(10, X, 3e5)
    res["grid"] = [int(t) for t in grid]
    gaps = [0.05, 0.08, 0.12, 0.2, 0.3, 0.5, 0.75, 1.0]
    res["gaps"] = gaps
    res["runs"] = RUNS
    jobs = [(name, i, j, gap, grid) for i, name in enumerate(RUNS) for j, gap in enumerate(gaps)]
    with multiprocessing.Pool(4) as pool:
        res["curves"] = dict(pool.map(one, jobs, chunksize=1))
    print("curves", round(time.time() - t0, 1), "s", flush=True)
    # normalised counts on a very long grid (only the batch statistics are simulated)
    long_grid = power_grid(10, X, 1e200)
    res["long_logt"] = [float(np.log(float(t))) for t in long_grid]
    res["long"] = {}
    for i, beta in enumerate([1.6, 2.8]):
        rng = np.random.default_rng([SEED, 100, i])
        c = nap(means(1.0), long_grid, 40000, rng, beta, OMEGA)
        # the mean is dominated by a few runs: the quantiles are plotted, the mean is recorded
        res["long"][str(beta)] = summary(c) | {f"q{q}": np.percentile(c[:, :, 1], q, axis=0).tolist() for q in (5, 50, 95)}
    res["long_runs"] = 40000
    print("long", round(time.time() - t0, 1), "s")
    (HERE / "results.json").write_text(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
