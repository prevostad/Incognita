"""Checks for the insurance of arm 1 in a bandit with Gaussian covariates (thm:covariates).

Usage: python3 covariates.py [parts] > covariates.txt      (under one minute; without argument, all the parts)

1. The estimates of one block (def:test-explore): frequency of a deviation beyond the bounds used in the proof.
2. The inequality v(a1, r1) > v(a2, r2) / 3 under the conditions of the proof (grid).
3. The first phase with the constants of the definition, when the estimates are the worst ones allowed on the good event:
   regret of the exploration divided by sqrt(d) log(T)^(7/2) / h, over a grid of problems (a, rho), and the decision.
4. The numerical constants of the lower bound, on a grid of (d, T, B).
5. The law of the statistic when the contexts are chosen: the largest eigenvalue that a learner can build by a choice of
   n contexts among T. It is reported through the ratio of the signal to the noise of sum_{i<j} y_i y_j <z_i, z_j>.
"""
import math
import sys
import numpy as np
from scipy.stats import norm

rng = np.random.default_rng(20270104)


def v(a, r):
    """E (r G - a)_+ for G standard normal."""
    a, r = np.asarray(a, float), np.asarray(r, float)
    u = np.clip(a / np.maximum(r, 1e-12), -1e6, 1e6)
    return np.where(r > 1e-12, r * (norm.pdf(u) - u * norm.sf(u)), np.maximum(-a, 0))


def blocks():
    print("1. one block: frequency of |A-a| > 8/sqrt(n) and of |U-rho^2| > 23 rho/sqrt(n) + 91 sqrt(d)/n (bound 1/8);"
          " quantile 7/8 of the deviations over sqrt(d)/n + rho/sqrt(n)")
    for d, n in ((1, 2), (10, 8), (100, 64), (400, 64), (400, 1024)):
        for rho in (0.0, 0.1, 1.9):
            a, runs = 0.3, 200
            th = np.zeros(d)
            th[0] = rho
            dev_a, dev_u = np.empty(runs), np.empty(runs)
            for i in range(runs):
                z = rng.standard_normal((n, d))
                arm = rng.integers(0, 2, n)
                g = np.where(arm == 1, -a / 2 + z @ th / 2, a / 2 - z @ th / 2)
                W = 2 * (2 * arm - 1) * (g + rng.standard_normal(n))
                s = W @ z
                dev_a[i] = abs(-W.mean() - a)
                dev_u[i] = abs((s @ s - (W ** 2 * (z ** 2).sum(1)).sum()) / (n * (n - 1)) - rho ** 2)
            bound = 23 * rho / math.sqrt(n) + 91 * math.sqrt(d) / n
            print(f"   d={d:4d} n={n:5d} rho={rho:.1f}: {np.mean(dev_a > 8 / math.sqrt(n)):.3f} {np.mean(dev_u > bound):.3f}"
                  f"   {np.quantile(dev_u, 7 / 8) / (math.sqrt(d) / n + rho / math.sqrt(n)):.2f}")


def lipschitz():
    worst = math.inf
    for L in (math.log(3), 2, 5, 20, 50):
        for u in np.linspace(-20, math.sqrt(L), 2001):
            worst = min(worst, float(v(u + 1 / (8 * math.sqrt(L)), 1 - 1 / (8 * L)) / v(u, 1.0)))
    print(f"2. least ratio v(P')/v(P''): {worst:.3f} (needed: more than 1/3)")


def phase_one():
    worst, wrong = 0.0, 0
    avals = np.concatenate([-np.geomspace(1e-6, 1.4, 12), [0], np.geomspace(1e-6, 1.4, 25)])
    rvals = np.concatenate([[0], np.geomspace(1e-6, 1.4, 25)])
    a, rho, sa, su = (x.ravel() for x in np.meshgrid(avals, rvals, [-1, 0, 1], [-1, 0, 1], indexing="ij"))
    loss = v(a, rho)
    for d in (1, 100, 10 ** 4, 10 ** 6):
        for T in (10 ** 6, 10 ** 9, 10 ** 14):
            L = math.log(T)
            J = math.ceil(12 * L)
            for h in np.geomspace(math.sqrt(d / T), 1, 6):
                n, used = 2, 0
                spent = np.full(len(a), float(T))               # rounds of exploration
                open_ = np.ones(len(a), bool)
                while used < T and open_.any():
                    used += J * n
                    ea, b, c = 8 / math.sqrt(n), 23 / math.sqrt(n), 91 * math.sqrt(d) / n
                    A, U = a + sa * ea, rho ** 2 + su * (b * rho + c)
                    # compatible r: |U - r^2| <= b r + c
                    hi = (b + np.sqrt(b * b + 4 * np.maximum(U + c, 0))) / 2
                    lo = np.where(U > c, (-b + np.sqrt(b * b + 4 * np.maximum(U - c, 0))) / 2, 0)
                    small = v(np.minimum(A + ea, 2), np.maximum(lo, 0))
                    large = v(np.maximum(A - ea, -2), np.minimum(hi, 2))
                    reject = open_ & (small >= h)
                    accept = open_ & ~reject & (large <= 3 * h)
                    wrong += int((loss[reject] < h * (1 - 1e-9)).sum() + (loss[accept] > 3 * h * (1 + 1e-9)).sum())
                    spent[reject | accept] = min(used, T)
                    open_ &= ~(reject | accept)
                    n *= 2
                worst = max(worst, float((spent * np.hypot(a, rho)).max()) * h / (math.sqrt(d) * L ** 3.5))
        print(f"3. d={d:8d}: largest regret of the exploration / (sqrt(d) log(T)^3.5 / h) so far {worst:.3g},"
              f" wrong decisions {wrong}", flush=True)


def lower():
    bad = count = 0
    for d in (1, 10, 10 ** 3, 10 ** 6):
        for T in (10 ** 3, 10 ** 5, 10 ** 8, 10 ** 12):
            L = math.log(T)
            lo, hi = d ** 0.25 * math.sqrt(T), T / (2500 * math.sqrt(L))
            if lo > hi:
                continue
            for B in np.geomspace(lo, hi, 9):
                rho = 250 * B / T
                n = math.floor(math.sqrt(d) / (80 * L * rho ** 2) + 1e-9)
                x = math.sqrt(6 * L)
                tail = 2 * (x * norm.pdf(x) + norm.sf(x))                      # E G^2 1(|G| > x)
                info = (16 / 15) * (6 * L * rho ** 2 * n + T * rho ** 2 * tail)
                Q = 2 * rho ** 2 / d * info
                kl = (32 / 15) * (6 * L * n * Q + 2 * T * rho ** 2 * tail)
                tv = math.sqrt(kl / 2) + 2 * T * norm.sf(1 / (4 * rho))
                tests = [n >= 1, n <= 0.003 * T, 1 / (4 * rho) >= x, tail <= T ** -2.0, 2 * rho ** 2 <= 1, 0.25 + tv <= 0.38,
                         0.62 * norm.sf(2) * T - 0.15 * math.sqrt(T) - n >= T / 200,
                         rho * n / 4 >= math.sqrt(d) * T / (160000 * L * B) * (1 - 1e-9)]
                bad += sum(not t for t in tests)
                count += len(tests)
    print(f"4. constants of the lower bound: {bad} violations of {count}")


def selection():
    print("5. signal/noise of the test, in units of rho^2 n / sqrt(d): random contexts, and contexts chosen along one direction")
    d, T = 400, 20000
    z = rng.standard_normal((T, d))
    for n in (50, 200, 1000):
        for name, pick in (("random", z[:n]), ("chosen", z[np.argsort(-np.abs(z[:, 0]))[:n]])):
            G = pick @ pick.T
            off = np.sqrt(((G ** 2).sum() - (np.diag(G) ** 2).sum()) / 2)
            print(f"   n={n:5d} {name}: {off / d / (n / math.sqrt(d)):.3f}")


PARTS = {"1": blocks, "2": lipschitz, "3": phase_one, "4": lower, "5": selection}
for part in sys.argv[1:] or PARTS:
    PARTS[part]()
