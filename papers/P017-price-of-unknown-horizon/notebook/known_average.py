"""Value of the limit game for two arms with a known average mean (prop:known-average).

The worst risk of the myopic policy at time 1 is sup_d d * int_0^1 E exp(-d|N| sqrt(s) - d^2 s/2) ds,
N standard Gaussian. For rewards of standard deviation 1/2 the constant is half of it.
Also a direct simulation of the myopic policy at the worst d. Run: python3 known_average.py
"""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar
from scipy.stats import norm


def risk(d):
    # E exp(-c|N| - c^2/2) = 2 P(N > c), with c = d sqrt(s)
    return d * quad(lambda s: 2 * norm.sf(d * np.sqrt(s)), 0, 1)[0]


res = minimize_scalar(lambda d: -risk(d), bounds=(0.1, 5), method="bounded")
print(f"worst d = {res.x:.4f}, value = {-res.fun:.4f}, half = {-res.fun / 2:.4f}")

rng = np.random.default_rng(0)
n, runs, d = 4000, 20000, res.x
diff, pulls2 = np.zeros(runs), np.zeros(runs)
for _ in range(n):
    first = diff > 0
    # the increment of X_1 - X_2 has drift d per unit of time in the instance (d, -d), whichever arm is pulled
    diff += d / n + rng.standard_normal(runs) / np.sqrt(n)
    pulls2 += ~first
print(f"simulated risk at d: {2 * d * pulls2.mean() / n:.4f}")
