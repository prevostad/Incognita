"""Checks of the exponent Gamma_c for sources of size c log T (P021, thm:logsize, cor:logsize). A few seconds.

1. Known bound (profile 0 up to L, 1 beyond), Bernoulli laws: the double supremum of thm:logsize, by brute force
   over u and P' = Ber(p), against the closed form of cor:logsize(ii).
2. Exact computation of P(the source of arm 1 alone keeps the index of arm 1 below the level x after round t), which
   drives the exponent when n_1 is negligible: for finite T, sum_t P(n kl(hat p, y) > log t), against Gamma_c.
"""
import math

import numpy as np


def kl(p, q):
    p = np.asarray(p, float)
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(p > 0, p * np.log(p / q), 0) + np.where(p < 1, (1 - p) * np.log((1 - p) / (1 - q)), 0)


def brute(c, r, y, mp, b=1.):
    """sup over u, p of u - r E_u(p) - c kl(p, mp); E_u(p) = max(u(1-b), u - c kl+(p, y))."""
    p = np.linspace(0, 1, 4001)[:-1]
    u = np.linspace(0, 1, 1001)[:, None]
    k = np.where(p < y, kl(p, y), 0)
    e = np.maximum(np.maximum(u * (1 - b), u - c * k), 0)
    return (u - r * e - c * kl(p, mp)).max()


def closed(c, y, mp):
    if mp >= y:
        return 0.
    if c <= 1 / math.log(1 / (1 - y)):
        return c * math.log((1 - mp) / (1 - y))
    if c >= 1 / kl(mp, y):
        return 1.
    lo, hi = 0., mp      # kl(p, y) = 1/c, decreasing in p on [0, y]
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if kl(mid, y) > 1 / c else (lo, mid)
    return 1 - c * float(kl(lo, mp))


err = 0
for y, mp in ((.4, .35), (.5, .2), (.6, .55), (.3, .35)):
    for r in (1., 1.7, 4.):
        for c in (.3, 1., 2., 5., 20., 100., 400.):
            err = max(err, abs(brute(c, r, y, mp) - closed(c, y, mp)))
print("known bound, largest gap between brute force and closed form: %.1e" % err)

y, mp, c = .5, .3, 4.
print("y=%.1f mu'=%.1f c=%g: Gamma_c = %.3f" % (y, mp, c, closed(c, y, mp)))
for lT in (20, 100, 500, 2500, 12500):
    n = int(c * lT)
    j = np.arange(n + 1)
    lg = np.array([math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1) for i in j])
    lp = lg + j * math.log(mp) + (n - j) * math.log(1 - mp)
    k = np.where(j / n < y, n * kl(j / n, y), 0)
    # sum over t <= T of 1(k > log t) = exp(min(k, log T)), for k > 0
    v = np.where(k > 0, lp + np.minimum(k, lT), -np.inf)
    m = v.max()
    print("  log T = %5d: log(sum)/log T = %.3f" % (lT, (m + math.log(np.exp(v - m).sum())) / lT))
