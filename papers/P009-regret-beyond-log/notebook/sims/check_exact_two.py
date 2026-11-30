"""Path-by-path check of the exact representation (eq:exact-two) of the paper, for frozen Gaussian indices
with two arms.

For each run, the bandit is simulated on two stacks of rewards (optimal mean 0, other mean -Delta), and the
count N_a(T) of the sub-optimal arm is compared with

    1 + sum_{x=2}^{T-1} 1{ V(x-1) - Delta > V'(T-x) },

where V(n) (resp. V'(n)) is the running minimum over k <= n of the centred index Zbar_k + bonus(k) of the
sub-optimal (resp. optimal) stack. The identity holds outside ties, which have probability zero.

Usage: python check_exact_two.py   (numpy only; about ten seconds; writes ../out/check_exact_two.txt)
"""
import math
import os

import numpy as np


def log_plus(x):
    return np.maximum(np.log(np.maximum(x, 1e-300)), 0.0)


def bonus(alg, T, K=2):
    n = np.arange(1, T + 1, dtype=float)
    if alg == "MA-3":
        kM, cM, gam, Y0, vs, zeta = 16.0, 0.5, 1.0, 3.0, 0.0, 1.0
        L = math.log(T)
        ll = math.log(L)
        ellT = max(cM + 0.5, L - 1.5 * ll - max(math.log(ll), 0.0) - vs)
        y = np.log1p(T / (kM * K * n))
        level = np.minimum(ellT + zeta * log_plus(ellT / n), cM + y + gam * np.log1p(np.minimum(y, Y0)))
        return np.sqrt(2.0 * level / n)
    if alg == "KL-UCB-switch":
        return np.sqrt(2.0 * log_plus(T / (K * n)) / n)
    if alg == "MOSS":
        return np.sqrt(4.0 * log_plus(T / (K * n)) / n)
    raise ValueError(alg)


def check(alg, delta, T, runs, rng):
    b = bonus(alg, T)                                   # b[n-1] = bonus at the count n
    z_opt = rng.standard_normal((runs, T))              # centred stack of the optimal arm (mean 0)
    z_sub = rng.standard_normal((runs, T))              # centred stack of the other arm (mean -delta)
    # simulation of the bandit: one pull of each arm, then the largest index (ties: arm 0)
    n = np.ones((runs, 2), dtype=np.int64)
    s = np.stack([z_opt[:, 0], z_sub[:, 0] - delta], axis=1)
    rows = np.arange(runs)
    for _ in range(2, T):
        idx = s / n + b[n - 1]
        pull = np.argmax(idx, axis=1)
        k = n[rows, pull]                               # the next sample is the (k+1)-th of the stack
        new = np.where(pull == 0, z_opt[rows, np.minimum(k, T - 1)], z_sub[rows, np.minimum(k, T - 1)] - delta)
        s[rows, pull] += new
        n[rows, pull] += 1
    n_sub = n[:, 1]
    # the representation
    counts = np.arange(1, T + 1, dtype=float)
    v_sub = np.minimum.accumulate(np.cumsum(z_sub, axis=1) / counts + b, axis=1)   # V(n), n = 1..T
    v_opt = np.minimum.accumulate(np.cumsum(z_opt, axis=1) / counts + b, axis=1)   # V'(n)
    x = np.arange(2, T)                                 # x = 2..T-1
    rep = 1 + np.sum(v_sub[:, x - 2] - delta > v_opt[:, T - x - 1], axis=1)
    return int(np.sum(rep != n_sub)), float(n_sub.mean())


def main():
    T, runs = 300, 3000
    rng = np.random.default_rng(20261130)
    lines = [f"Path-by-path check of eq:exact-two, T = {T}, {runs} runs per (algorithm, gap)"]
    total = 0
    for alg in ("MA-3", "KL-UCB-switch", "MOSS"):
        for delta in (0.2, 0.5, 1.0):
            bad, mean = check(alg, delta, T, runs, rng)
            total += runs
            lines.append(f"{alg:14s} Delta = {delta:3.1f}: mismatches {bad} / {runs}   (mean count {mean:.2f})")
    lines.append(f"total runs {total}")
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "out", "check_exact_two.txt")
    with open(out, "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
