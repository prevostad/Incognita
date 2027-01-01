"""Checks of the price of an unknown horizon (P021, thm:logsize, cor:logsize(iii)). A few seconds.

Profile 0 up to L and b beyond, one source, Bernoulli laws. Brute force over u and P' = Ber(p):
Gamma_u = sup_p { u - r E_u(p) - c kl(p, mu'_1) },  E_u(p) = max(u(1-b), u - c kl+(p, y)).
1. b = 1: the inequalities and the equality of cor:logsize(iii).
2. Table of Gamma_1 and of sup_u Gamma_u for the instance of the experiments.
3. Two sources, count profile (b_0 = 0, b_1 = b, b_2 = 1): Gamma_1 and sup_u Gamma_u.
"""
import math

import numpy as np


def kl(p, q):
    p = np.asarray(p, float)
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(p > 0, p * np.log(p / q), 0) + np.where(p < 1, (1 - p) * np.log((1 - p) / (1 - q)), 0)


p = np.linspace(0, 1, 4001)[:-1]
u = np.linspace(0, 1, 1001)[:, None]


def gammas(c, r, y, mp, b=1.):
    k = np.where(p < y, kl(p, y), 0)
    e = np.maximum(np.maximum(u * (1 - b), u - c * k), 0)
    g = (u - r * e - c * kl(p, mp)).max(axis=1)
    return g[-1], g.max()


bad, equal = 0, 0
for y, mp in ((.4, .35), (.5, .2), (.6, .55), (.3, .1)):
    for r in (1.2, 1.74, 4.):
        for cbar in (.1, .2, .4, .7, .95, 1.1, 2., 10., 60.):
            c = cbar / math.log(1 / (1 - y))
            g1, glog = gammas(c, r, y, mp)
            if cbar <= 1:
                bad += g1 > glog - (r - 1) * (1 - cbar) + 1e-3
                bad += cbar <= 1 - 1 / r and g1 > 1e-9
            else:
                equal = max(equal, abs(g1 - glog))
print("cor:logsize(iii): violations %d, largest gap in the equality case %.1e" % (bad, equal))

r, y, mp = math.log(.3) / math.log(.5), .4, .35
print("instance of the experiments: threshold bar c = 1 at c = %.2f; zero exponent up to c = %.2f"
      % (1 / math.log(1 / (1 - y)), (1 - 1 / r) / math.log(1 / (1 - y))))
for b in (.5, .75, 1.):
    for c in (.5, 1, 2, 5, 10, 20, 50, 100, 200):
        g1, glog = gammas(c, r, y, mp, b)
        print("  b=%.2f c=%5.1f  T known %.3f  T unknown %.3f" % (b, c, max(0, g1), glog))

q = np.linspace(0, .5, 201)
Q1, Q2 = np.meshgrid(q, q)
k1, k2 = np.where(Q1 < y, kl(Q1, y), 0), np.where(Q2 < y, kl(Q2, y), 0)
print("two sources, means of arm 1: 0.35 (bad), 0.45 (good)")
for b in (.5, .75):
    for c in (2, 10, 50):
        cost = c * (kl(Q1, .35) + kl(Q2, .45))
        g = []
        for v in np.linspace(0, 1, 101):
            e = np.maximum(np.maximum(v - c * (k1 + k2), v * (1 - b) - c * np.minimum(k1, k2)), 0)
            g.append((v - r * e - cost).max())
        print("  b_1=%.2f c=%3d  T known %.3f  T unknown %.3f" % (b, c, max(0, g[-1]), max(g)))
