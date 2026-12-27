"""Numerical check of lem:informative: for an exchangeable prior rho on {sum g = 0}, at a state where the
posterior means of arms 1 and 2 are equal and a_1 > a_2, the quantity q_i = int (g_i-gbar)^2 Lambda_g rho
is strictly smaller for arm 1.  Run: python3 check_ties.py"""
import itertools
import numpy as np
from scipy.optimize import brentq

rng = np.random.default_rng(0)
worst, bad, n = np.inf, 0, 0
for trial in range(4000):
    K = rng.integers(2, 6)
    pts = []
    for _ in range(rng.integers(1, 5)):
        g = rng.standard_normal(K) * np.exp(rng.normal(0, 1))
        if rng.random() < .3:
            g[: K // 2] = g[0]
        pts.append((g - g.mean(), rng.exponential() * np.exp(rng.normal(0, 2))))
    G = np.array([p[list(s)] for p, _ in pts for s in itertools.permutations(range(K))])
    r = np.array([m for _, m in pts for s in itertools.permutations(range(K))])
    a = rng.dirichlet(np.ones(K)) * rng.uniform(.1, 1)
    if a[0] < a[1]:
        a[[0, 1]] = a[[1, 0]]
    u = a.sum()
    x = rng.standard_normal(K) * np.sqrt(a) * 2
    gb = G @ a / u

    def lam(xi):
        y = x.copy(); y[0] += xi; y[1] -= xi
        e = G @ (y - a * y.sum() / u) - .5 * ((G - gb[:, None]) ** 2 @ a)
        return r * np.exp(e - e.max())

    f = lambda xi: ((G[:, 0] - G[:, 1]) * lam(xi)).sum()
    if f(-200) * f(200) >= 0:
        continue
    l = lam(brentq(f, -200, 200, xtol=1e-13)); l /= l.sum()
    q = [((G[:, i] - gb) ** 2 * l).sum() for i in (0, 1)]
    A = ((G[:, 0] - G[:, 1]) ** 2 * l).sum()
    rel = (q[1] - q[0]) / A / ((a[0] - a[1]) / u)     # observed: always >= 1, with equality for K = 2
    n += 1; worst = min(worst, rel); bad += rel < 1 - 1e-6
print("states", n, "violations", bad, "min of (q2-q1)u/(A(a1-a2))", worst)
