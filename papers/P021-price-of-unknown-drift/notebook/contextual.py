"""Checks for the contextual bandits: lem:squarecb and thm:contextual-lower.

Usage: python3 contextual.py > contextual.txt      (a few seconds)

Part 1. The per-round inequality of the proof of lem:squarecb, on random predictions and truths.
Part 2. The numerical constants of the proof of thm:contextual-lower, and the mixture of its Steps 2 to 6 on
small cases.
The simulation of an insured policy is in insured.py.
"""
import math
import numpy as np

SEED = 20270101
rng = np.random.default_rng(SEED)


def part1(n=200000):
    worst = -np.inf
    for _ in range(n // 1000):
        K = int(rng.integers(2, 7))
        gam = rng.uniform(1, 1000)
        gh = rng.random((1000, K))
        gs = np.clip(gh + rng.normal(size=(1000, K)) * rng.choice([0.02, 0.2, 1.0]), 0, 1)
        r, top = np.arange(1000), gh.argmax(1)
        p = 1 / (K + gam * (gh[r, top][:, None] - gh))
        p[r, top] = 0
        p[r, top] = 1 - p.sum(1)
        reg = gs.max(1) - (p * gs).sum(1)
        worst = max(worst, (reg - 2 * K / gam - gam / 2 * (p * (gh - gs) ** 2).sum(1)).max())
    print(f"Part 1: {n} random rounds; largest left minus right side in the proof of lem:squarecb (must be <= 0): {worst:.2e}")


def part2():
    print("Part 2: constants of the lower bound")
    bad, count = 0, 0
    for K in (2, 3, 10, 100):
        for T in (10 ** 3, 10 ** 4, 10 ** 8, 10 ** 30):
            lo = 8 * math.log(4 * K * math.log(K * T))
            for lm in np.geomspace(lo, max(lo, min(T / K, 1e6)), 60):         # lm = log m
                if K * lm > T:
                    continue
                L = math.log(K * T)
                for frac in (1, 0.3, 1e-2, 1e-4):
                    B = math.sqrt(K * T * lm) / 4096 * frac
                    D = min(1 / 32, K * lm / (34320 * B))
                    n = math.ceil(8 * B / D)
                    a = 0.5 - D
                    v = 16 * D * D / (a * (1 - a))
                    lim = 16 * n / K
                    sig2 = math.exp(-lm / 4)
                    var = v * sig2 * (n / 2 * L + 1)
                    tests = [v <= 65 * D * D, n <= T / 16 + 1, v * (lim + 1) + v * n / K ** 2 <= lm / 4 + math.log(2),
                             var <= 0.01, n / K + math.sqrt(n * sig2 * (n / 2 * L + 1)) <= 2 * n / K,
                             T / 2 - n - 0.36 * T >= T / 32,
                             D * T / 32 >= min(T / 1024, K * T * lm / (1.1e6 * B)) * (1 - 1e-9)]
                    bad += sum(not x for x in tests)
                    count += len(tests)
    print(f"   violations of the numerical inequalities: {bad} of {count}")
    # second moment of the frozen mixture when the learner pulls the arm with the largest signal, or follows one policy
    for K, m, D, T, n in ((2, 4096, 0.03, 400, 150), (5, 4096, 0.03, 400, 300)):
        a = 0.5 - D
        v = 16 * D * D / (a * (1 - a))
        lim = 16 * n / K
        for mode in ("largest signal", "policy 1"):
            zs, frozen = [], []
            for _ in range(60):
                lam, M, N = np.ones(m), np.zeros(m), 0
                for t in range(T):
                    if N >= n:
                        break
                    pi = rng.integers(K, size=m)                  # arm 0 is the safe arm
                    active = M < lim
                    if mode == "policy 1":
                        k = pi[0]
                    else:
                        k = int(np.argmax(np.bincount(pi[active], weights=lam[active], minlength=K)[1:])) + 1
                    if k == 0:
                        continue
                    y = float(rng.random() < a)
                    hit = pi == k
                    lam = np.where(active, lam * (1 + 4 * D * (hit - 1 / K) * (y - a) / (a * (1 - a))), lam)
                    M += hit
                    N += 1
                zs.append(lam.mean())
                frozen.append((M >= lim).mean())
            print(f"   K={K}, m={m}, v n/K={v * n / K:.1f}, log m={math.log(m):.1f}, pulls: {mode}: "
                  f"mean of Z {np.mean(zs):.3f}, sd {np.std(zs):.3f}, frozen {np.mean(frozen):.4f}")


part1()
part2()
