"""Numerical checks of the closed formulas of P021 (a few seconds). Usage: python3 checks.py"""
import itertools
import math

import numpy as np

rng = np.random.default_rng(20270101)


def kl(p, q):
    a = p * math.log(p / q) if p > 0 else 0.
    b = (1 - p) * math.log((1 - p) / (1 - q)) if p < 1 else 0.
    return a + b


def kplus(p, q):
    return kl(p, q) if q > p else 0.


# 1. Corollary cor:count against a grid search over s (M = 2, Bernoulli laws).
worst = 0
for _ in range(60):
    mus = rng.uniform(.3, .9)
    mp = rng.uniform(.05, .95, 2)
    L = rng.uniform(.02, .5, 2)
    b = np.sort(rng.uniform(0, 1, 3))
    c = rng.uniform(0, 12, 2)
    grid = [np.unique(np.concatenate([np.linspace(0, mus, 250), [max(mus - L[i], 0)]])) for i in range(2)]
    cost = [np.array([c[i] * kplus(mp[i], s) for s in grid[i]]) for i in range(2)]
    viol = [(mus - grid[i] > L[i] + 1e-12).astype(int) for i in range(2)]
    val = 1 - b[viol[0][:, None] + viol[1][None, :]] - cost[0][:, None] - cost[1][None, :]
    y = np.sort([c[i] * kplus(mp[i], max(mus - L[i], 0)) for i in range(2)])
    formula = max(1 - b[q] - y[:2 - q].sum() for q in range(3))
    worst = max(worst, abs(val.max() - formula))
print("count profile, largest error against the grid: %.2e" % worst)

# 2. r for Bernoulli laws, Corollary cor:sharp(i).
worst = 0
for m1, m2 in itertools.product((.3, .5, .7, .95), (.1, .25, .45, .65)):
    if m2 < m1:
        p = np.linspace(0, m2 - 1e-4, 5000)
        r = min(kl(x, m1) / kl(x, m2) for x in p)
        worst = max(worst, abs(r - math.log(1 - m1) / math.log(1 - m2)))
print("r for Bernoulli laws, largest error: %.2e" % worst)

# 3. kl(1/2-u, 1/2+u) <= 16 u^2 on (0, 1/4].
u = np.linspace(1e-4, .25, 2000)
print("max of kl(1/2-u,1/2+u)/(16 u^2): %.3f" % max(kl(.5 - x, .5 + x) / (16 * x * x) for x in u))

# 4. Lemma lem:moment: Monte Carlo of E exp((1+rho/2) sup_n n Kinf(hat P_n, m-eps)), Bernoulli, n <= 3000.
for m, eps in ((.5, .3), (.7, .4), (.3, .2)):
    rho = eps ** 2 / math.log(1 / eps)
    C = 1 + (1 + 2 / rho) / eps ** 2
    n = np.arange(1, 3001)
    tot, runs = 0., 4000
    for _ in range(runs):
        ph = np.cumsum(rng.random(3000) < m) / n
        q = m - eps
        with np.errstate(divide="ignore", invalid="ignore"):
            k = np.where(ph > 0, ph * np.log(ph / q), 0) + np.where(ph < 1, (1 - ph) * np.log((1 - ph) / (1 - q)), 0)
        tot += math.exp((1 + rho / 2) * max(0., (n * np.where(ph < q, k, 0)).max()))
    print("moment, m=%.1f eps=%.1f: Monte Carlo %.2f, bound %.0f" % (m, eps, tot / runs, C))

# 5. Exponent for the bad source of the experiments.
r = math.log(.3) / math.log(.5)
print("K_2 = %.4f, K'_2 = %.4f, r = %.3f, Gamma(1/2) = %.3f, Gamma(3/4) = %.3f"
      % (kl(.5, .7), kl(.45, .6), r, 1 - .5 * r, 1 - .25 * r))
