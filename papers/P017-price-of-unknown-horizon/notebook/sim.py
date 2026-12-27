"""Two-armed Gaussian bandits (variance 1): regret of anytime policies at all times, over a grid of gaps.

Policies:
  moss   MOSS-anytime (Degenne and Perchet 2016, Algorithm 1), alpha = 1.35, scaled to variance 1
  klucb  KL-UCB, exploration log t + 3 log log t
  ts     Thompson sampling, flat prior
  imed   IMED
  lag    threshold rule with parameters (c, b): pull the less pulled arm (count s of t) if and only if
         mean_other - mean_less <= c (1 - 2 s/t)^b sqrt(t) / (s (1 - s/t))

Usage: python3 sim.py tune          (search over c, b; printed)
       python3 sim.py run results.json 0.42 0.5       (all policies, 4000 runs per gap)
       python3 sim.py lag results_lag.json 0.42 0.5   (the threshold rule, 16000 runs per gap)
"""
import json
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np


def simulate(policy, N, runs, seed, c=0.0, b=1.0):
    rng = np.random.default_rng(seed)
    gaps = []
    g = 1.6
    while g > 1.5 / N**0.5:
        gaps.append(g)
        g /= 1.2
    gaps = np.array(gaps)
    G = len(gaps)
    checks = sorted({round(10 ** (k / 10)) for k in range(10, 60) if 10 ** (k / 10) <= N * 1.0001})
    shape = (G, runs)
    good = rng.random(shape) < 0.5  # True: arm 0 is the good arm
    mu0 = np.where(good, gaps[:, None], 0.0)
    mu1 = np.where(good, 0.0, gaps[:, None])
    z = rng.standard_normal((2,) + shape)
    S0, S1 = mu0 + z[0], mu1 + z[1]
    n0, n1 = np.ones(shape), np.ones(shape)
    out = []
    for t in range(2, N):
        x, y = S0 / n0, S1 / n1
        if policy == "moss":
            i0 = x + np.sqrt(4.7 * np.maximum(np.log(t / (2 * n0)), 0) / n0)
            i1 = y + np.sqrt(4.7 * np.maximum(np.log(t / (2 * n1)), 0) / n1)
            first = i0 > i1
            tie = i0 == i1
        elif policy == "klucb":
            f = max(np.log(t) + 3 * np.log(np.log(max(t, 3))), 0)
            first = x + np.sqrt(2 * f / n0) > y + np.sqrt(2 * f / n1)
            tie = None
        elif policy == "ts":
            e = rng.standard_normal(shape, dtype=np.float32)
            first = x - y + e * np.sqrt(1 / n0 + 1 / n1) > 0
            tie = None
        elif policy == "imed":
            d = x - y
            first = n0 * np.minimum(d, 0) ** 2 / 2 + np.log(n0) < n1 * np.maximum(d, 0) ** 2 / 2 + np.log(n1)
            tie = None
        else:
            less0 = n0 <= n1
            s = np.minimum(n0, n1)
            lead = np.where(less0, y - x, x - y)
            level = c * (1 - 2 * s / t) ** b * t**0.5
            pull_less = lead * s * (1 - s / t) <= level
            first = pull_less == less0
            tie = None
        if tie is not None and tie.any():
            first = np.where(tie, rng.random(shape) < 0.5, first)
        e = rng.standard_normal(shape, dtype=np.float32)
        S0 += np.where(first, mu0 + e, 0.0)
        S1 += np.where(first, 0.0, mu1 + e)
        n0 += first
        n1 += ~first
        if t + 1 in checks:
            reg = gaps[:, None] * np.where(good, n1, n0)
            out.append([t + 1, reg.mean(1).tolist(), (reg.std(1) / runs**0.5).tolist()])
    return {"policy": policy, "c": c, "b": b, "N": N, "runs": runs, "seed": seed, "gaps": gaps.tolist(), "checks": out}


def summary(r, n_min):
    """Largest R_n/sqrt n over the gaps, for each checkpoint n >= n_min."""
    res = []
    for n, m, s in r["checks"]:
        if n >= n_min:
            k = int(np.argmax(m))
            res.append((n, m[k] / n**0.5, s[k] / n**0.5, r["gaps"][k] * n**0.5))
    return res


def _call(a):
    return simulate(*a)


if __name__ == "__main__":
    if sys.argv[1] == "tune":
        jobs = [("lag", 1500, 3000, 1, c, b) for b in (0.5, 1.0, 2.0) for c in (0.0, 0.1, 0.2, 0.3, 0.4, 0.55)]
        with ProcessPoolExecutor(4) as ex:
            for r in ex.map(_call, jobs):
                w = summary(r, 200)
                top = max(w, key=lambda u: u[1])
                print(f"b={r['b']} c={r['c']}: max over n of the worst case {top[1]:.4f} +- {top[2]:.4f}"
                      f" (n={top[0]}, gap sqrt n={top[3]:.2f}); average over n {np.mean([u[1] for u in w]):.4f}", flush=True)
    elif sys.argv[1] == "lag":  # four more seeds for the threshold rule, pooled into OUT.json
        c, b = float(sys.argv[3]), float(sys.argv[4])
        with ProcessPoolExecutor(4) as ex:
            res = list(ex.map(_call, [("lag", 10000, 4000, 100 + i, c, b) for i in range(4)]))
        pooled = dict(res[0], runs=16000, seed=[100, 101, 102, 103])
        pooled["checks"] = [
            [cs[0][0], np.mean([x[1] for x in cs], axis=0).tolist(),
             (np.sqrt(np.sum(np.square([x[2] for x in cs]), axis=0)) / 4).tolist()]
            for cs in zip(*[r["checks"] for r in res])]
        with open(sys.argv[2], "w") as fh:
            json.dump(pooled, fh)
        print(" ".join(f"{n}:{v:.3f}({s:.3f})@{x:.1f}" for n, v, s, x in summary(pooled, 100)))
    else:
        c, b = float(sys.argv[3]), float(sys.argv[4])
        N, runs = 10000, 4000
        jobs = [(p, N, runs, 10 + i, c, b) for i, p in enumerate(["lag", "ts", "imed", "moss", "klucb"])]
        with ProcessPoolExecutor(4) as ex:
            res = list(ex.map(_call, jobs))
        with open(sys.argv[2], "w") as fh:
            json.dump(res, fh)
        for r in res:
            w = summary(r, 100)
            print(r["policy"], " ".join(f"{n}:{v:.3f}({s:.3f})@{x:.1f}" for n, v, s, x in w))
