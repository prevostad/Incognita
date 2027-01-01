"""Check of Theorems thm:insurance and thm:structure-worst: an insurance for any learner, and the worst-case
price of trusting a structure.

1. Lower bound, the counting step: for random vectors v (any shape), one of the two directions v, -v has at
   least K/2 suboptimal arms with a gap in [w/2, w], where w = max v - min v; and the KL bound 64 D^2/3.
2. The learner Trust-and-Challenge (Definition def:challenge), with the constants of the paper.
   Base learners: "line", the elimination with an optimal design for K arms on a line (d = 2), and "fixed",
   which always pulls arm 0 (a learner that trusts that arm 0 is the best one).
   Inside: the means are on a decreasing line, so both base learners are right. Outside: one arm is raised
   above the best one. We print the largest mean regret over the slopes, and check on every instance
      R <= R_base + (17 K log T / h) max(1, R_base / sqrt(K T log T))     and     R <= 15 h T.
   The handicaps are 1, 2, 4, 8 times the least one, sqrt(K log T / T): a challenger is pulled with
   probability 1, 1/2, 1/4, 1/8.
Usage: python3 challenge.py [big]
"""
import os
import sys
import time
from multiprocessing import Pool

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import numpy as np

SEED = 20270101
BIG = "big" in sys.argv
K, T, RUNS = (10, 200000, 4) if BIG else (50, 30000, 8)
D = 2
Z = np.stack([np.ones(K), np.linspace(0, 1, K)], axis=1)
SLOPES = [0.02, 0.05, 0.1, 0.2, 0.4]
H_MIN = np.sqrt(K * np.log(T) / T)
HANDICAPS = [m * H_MIN for m in (1, 2, 4, 8) if m * H_MIN <= 1]


def design(z, iters=2000):
    """Approximate G-optimal design on the rows of z (Fedorov-Wynn steps); returns (pi, max variance)."""
    n, d = len(z), np.linalg.matrix_rank(z)
    pi = np.full(n, 1.0 / n)
    for _ in range(iters):
        var = np.einsum("ki,ij,kj->k", z, np.linalg.pinv(z.T @ (pi[:, None] * z)), z)
        k = int(var.argmax())
        if var[k] <= 1.01 * d:
            break
        step = (var[k] / d - 1) / (var[k] - 1)
        pi *= 1 - step
        pi[k] += step
    return pi, var.max()


def line():
    """Elimination with an optimal design, as a generator: yields an arm, receives its reward."""
    logt, active, eps = np.log(T), np.arange(K), 0.5
    while True:
        z = Z[active]
        pi, _ = design(z)
        pi[pi < 1e-9] = 0
        count = np.ceil(1.5 * D * logt / eps**2 * pi).astype(int)
        v_inv = np.linalg.pinv(z.T @ (count[:, None] * z))
        total = np.zeros(D)
        for i, c in enumerate(count):
            for _ in range(c):
                total += z[i] * (yield int(active[i]))
        est = z @ (v_inv @ total)
        active = active[est >= est.max() - 2 * eps]
        eps /= 2


def fixed():
    while True:
        yield 0


BASES = {"line": line, "fixed": fixed}


def play(mu, kind, h, rng):
    """kind: a base learner or "ucb"; h: handicap, None for the base learner alone. Returns the pseudo-regret."""
    logt = np.log(T)
    gap = mu.max() - mu
    unif = rng.random(T)
    coin = rng.random(T)
    regret = 0.0
    if h is None and kind != "ucb":
        base = BASES[kind]()
        k = next(base)
        for t in range(T):
            regret += gap[k]
            k = base.send(float(unif[t] < mu[k]))
        return regret
    n = np.ones(K)
    s = (unif[:K] < mu).astype(float)
    regret = gap.sum()
    ucb = s + np.sqrt(1.5 * logt)
    t = K

    def pull(k):
        nonlocal t, regret
        y = float(unif[t] < mu[k])
        n[k] += 1
        s[k] += y
        ucb[k] = s[k] / n[k] + np.sqrt(1.5 * logt / n[k])
        regret += gap[k]
        t += 1
        return y

    if kind != "ucb":
        base = BASES[kind]()
        k = next(base)
        spent, budget, prob = 0.0, 5 * h * T, H_MIN / h
        while t < T and spent <= budget:
            top = int(ucb.argmax())
            excess = ucb[top] - ucb[k] - h
            y = pull(k)
            if excess > 0:
                spent += excess
                if t < T and coin[t] < prob:
                    pull(top)
            k = base.send(y)
    while t < T:
        pull(int(ucb.argmax()))
    return regret


def task(args):
    slope, inside, kind, h, seed = args
    rng = np.random.default_rng([SEED, seed, int(1000 * slope), int(inside)])
    mu = 0.5 + slope * (0.5 - Z[:, 1])
    if not inside:
        mu[K - 1 - seed % (K // 2)] = mu.max() + slope
    return play(mu, kind, h, rng)


def main():
    start = time.time()
    rng = np.random.default_rng(SEED)
    worst, ratio = np.inf, 0.0
    for _ in range(20000):
        size = int(rng.integers(2, 40))
        v = rng.random(size) ** rng.choice([0.1, 1, 10])
        v = (v - v.min()) / (v.max() - v.min())
        up = np.sum(1 - v[v < 1] >= 0.5)
        down = np.sum(v[v > 0] >= 0.5)
        worst = min(worst, max(up, down) / size)
        q, g = rng.uniform(3 / 8, 5 / 8), rng.uniform(1e-3, 1 / 8)
        top, low = q + g, max(q - g, 1e-9)
        kl = low * np.log(low / top) + (1 - low) * np.log((1 - low) / (1 - top))
        ratio = max(ratio, kl / (64 * g**2 / 3))
    print(f"check 1: least fraction of comparable gaps {worst:.3f} (claim: at least 0.5); "
          f"largest KL / bound {ratio:.3f} (claim: at most 1)")
    print(f"K={K}, d={D}, T={T}, {RUNS} runs; sqrt(dT)={np.sqrt(D*T):.0f}, sqrt(KT)={np.sqrt(K*T):.0f}, KT={K*T}")
    learners = [("ucb", None)] + [(b, h) for b in BASES for h in [None] + HANDICAPS]
    keys = [(b, h, i, x) for b, h in learners for i in (True, False) for x in SLOPES]
    jobs = [(x, i, b, h, s) for b, h, i, x in keys for s in range(RUNS)]
    with Pool(4) as pool:
        out = np.array(pool.map(task, jobs, chunksize=2)).reshape(-1, RUNS)
    mean = dict(zip(keys, out.mean(1)))
    err = dict(zip(keys, 2 * out.std(1, ddof=1) / np.sqrt(RUNS)))
    print("largest mean regret over the slopes", SLOPES, "(2 standard errors)")
    print(" base     h        inside          outside       product / (KT)")
    lt = np.log(T)
    for b, h in learners:
        x = max(SLOPES, key=lambda v: mean[b, h, True, v])
        y = max(SLOPES, key=lambda v: mean[b, h, False, v])
        p, q = mean[b, h, True, x], mean[b, h, False, y]
        name = "  none" if h is None else f"{h:6.3f}"
        print(f"{b:>5} {name}  {p:7.0f} ({err[b, h, True, x]:4.0f})  {q:8.0f} ({err[b, h, False, y]:5.0f})      {p*q/(K*T):.2f}")
        if h:
            for i in (True, False):
                for v in SLOPES:
                    r = mean[b, h, i, v]
                    assert r <= mean[b, None, i, v] + 17 * K * lt / h * max(1, mean[b, None, i, v] / np.sqrt(K * T * lt)) + err[b, h, i, v]
                    assert r <= 15 * h * T
        if b == "line":
            assert q >= T / 3712 * min(1 / 8, K / p)
    print(f"both bounds of the theorem hold on every instance; time {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
