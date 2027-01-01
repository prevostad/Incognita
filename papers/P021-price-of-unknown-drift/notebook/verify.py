"""Check of Theorem thm:uniform: the learner Trust-and-Verify (Definition def:verify), with b = 1/2.

Three Bernoulli arms. Base learners: "fixed", which always pulls arm 1 (it trusts that arm 1 is the best one),
and "klucb", KL-UCB at the level log T, which trusts nothing. We print the mean regret and the mean number of pulls
of each arm, and we check
  - the two bounds of (i);
  - the overlap: the pulls of each suboptimal arm are close to max(N_base, (1-b) log T / kl), not to the sum.
The rewards come from stacks that are common to the base learner alone and to the insured learner.
The budget of the paper is 5 sqrt(K T log T); "budget 1" replaces the constant 5 by 1 (not covered by the theorem).
Usage: python3 verify.py
"""
import os
import time
from multiprocessing import Pool

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import numpy as np

SEED = 20270101
K, T, RUNS, B = 3, 30000, 120, 0.5
LT = np.log(T)
GRID = np.arange(RUNS)


def kl(p, q):
    p = np.clip(p, 1e-12, 1 - 1e-12)
    q = np.clip(q, 1e-12, 1 - 1e-12)
    return p * np.log(p / q) + (1 - p) * np.log((1 - p) / (1 - q))


def kl_index(mean, n, z):
    lo, hi = mean.copy(), np.minimum(1.0, mean + np.sqrt(z / (2 * n)))
    for _ in range(18):
        mid = (lo + hi) / 2
        ok = n * kl(mean, mid) <= z
        lo, hi = np.where(ok, mid, lo), np.where(ok, hi, mid)
    return lo


def switch_index(mean, n, z):
    """The index B_k(t, z) of the paper."""
    return np.where(n <= LT**2, kl_index(mean, n, z), mean + np.sqrt(z / (2 * n)))


def play(args):
    mu, base, budget_constant, seed = args
    mu = np.array(mu)
    rng = np.random.default_rng([SEED, seed])
    cum = np.zeros((RUNS, K, T + 1), dtype=np.int32)
    cum[:, :, 1:] = np.cumsum(rng.random((RUNS, K, T)) < mu[None, :, None], axis=2)
    gap = mu.max() - mu
    row, col = GRID[:, None], np.arange(K)[None, :]

    def base_arm(asked):
        """Next arm of the base learner, from its own samples only."""
        if base == "fixed":
            return np.zeros(RUNS, dtype=int)
        rounds = asked.sum(1)
        n = np.maximum(asked, 1)
        idx = kl_index(cum[row, col, n] / n, n, LT)
        return np.where(rounds < K, np.minimum(rounds, K - 1), idx.argmax(1))

    asked = np.zeros((RUNS, K), dtype=int)
    if budget_constant is None:  # the base learner alone
        for _ in range(T):
            asked[GRID, base_arm(asked)] += 1
        return asked @ gap, asked
    z, h, budget = (1 - B) * LT, T ** (B - 1), budget_constant * np.sqrt(K * T * LT)
    n = np.ones((RUNS, K), dtype=int)
    spent, pending = np.zeros(RUNS), np.full(RUNS, -1)
    want = base_arm(asked)
    for _ in range(K, T):
        while True:  # the stored rewards are given to the base learner without any pull
            free = (pending < 0) & (spent <= budget) & (asked[GRID, want] < n[GRID, want])
            if not free.any():
                break
            asked[GRID[free], want[free]] += 1
            want = np.where(free, base_arm(asked), want)
        mean = cum[row, col, n] / n
        low = switch_index(mean, n, z)
        top = low.argmax(1)
        stopped, challenge = spent > budget, pending >= 0
        turn = ~challenge & ~stopped
        ucb = mean + np.sqrt(1.5 * LT / n)
        arm = np.where(challenge, pending, np.where(stopped, ucb.argmax(1), want))
        excess = np.maximum(low[GRID, top] - low[GRID, want] - h, 0)
        pending = np.where(turn & (excess > 0), top, -1)
        spent = spent + np.where(turn, excess, 0)
        n[GRID, arm] += 1
        asked[GRID[turn], want[turn]] += 1
        if base != "fixed":
            want = np.where(turn, base_arm(asked), want)
    return n @ gap, n


CASES = {"arm 1 is the best": (0.6, 0.5, 0.5), "arm 3 is the best": (0.6, 0.5, 0.8)}


def main():
    start = time.time()
    jobs = [(mu, base, c, 1) for base in ("klucb", "fixed") for mu in CASES.values() for c in (None, 5, 1)]
    with Pool(4) as pool:
        out = pool.map(play, jobs, chunksize=1)
    res = dict(zip(jobs, out))
    print(f"K={K}, T={T}, b={B}, {RUNS} runs")
    for name, mu in CASES.items():
        gap = max(mu) - np.array(mu)
        q = np.array([(1 - B) * LT / kl(m, max(mu)) if m < max(mu) else 0.0 for m in mu])
        print(f"{name}: means {mu}, (1-b) log T / kl =", np.array2string(q, precision=0, suppress_small=True))
        for base in ("fixed", "klucb"):
            alone = res[mu, base, None, 1]
            for c in (None, 5, 1):
                reg, n = res[mu, base, c, 1]
                label = "alone" if c is None else f"budget {c}"
                pulls = np.array2string(n.mean(0), precision=0, suppress_small=True)
                print(f"  {base:>6} {label:>9}: regret {reg.mean():7.1f} ({2 * reg.std(ddof=1) / np.sqrt(RUNS):5.1f})   pulls {pulls}")
                if c == 5:
                    assert reg.mean() <= 14 * np.sqrt(K * T * LT) + 5 * (1 + LT) ** 2 * T**B
                    assert reg.mean() <= 3 * alone[0].mean() + 11 * K * (1 + LT) ** 4 * T ** (1 - B)
                    want = (np.maximum(alone[1], q) @ gap).mean()
                    print(f"         sum of gap * E max(N_base, (1-b) log T / kl): {want:.1f}")
    print(f"the bounds (i) hold; time {time.time() - start:.0f} s")


if __name__ == "__main__":
    main()
