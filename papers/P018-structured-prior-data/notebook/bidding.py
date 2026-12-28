"""Checks for the price of an unknown horizon.  Run: python3 bidding.py  (about ten seconds; writes bidding.txt)

1. Fractional online bidding: least rho such that q[b, a] >= 0, nondecreasing in the stage a, satisfies
   sum_{b >= a} q[b, a] >= 1 and sum_b B_b q[b, a] <= rho B_a, with B_a = exp(h a), a <= m.  Should increase to e.
2. Upper bound: levels exp(i + U), first level above F: mean of the sum of all levels up to it, divided by F.
3. The Bernoulli model of the lower bound, for small m: divergences and the values v_a against B_a.
"""
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, brentq
from scipy.sparse import lil_matrix

OUT = open(Path(__file__).resolve().parent / "bidding.txt", "w")


def say(*a):
    print(*a)
    print(*a, file=OUT)


def rho_star(m, h):
    """variables p[b, s] >= 0 (increments), rho"""
    B = np.exp(h * np.arange(1, m + 1))
    nv = m * m + 1
    A = lil_matrix((2 * m, nv))
    rhs = np.zeros(2 * m)
    for a in range(m):
        for s in range(a + 1):
            for b in range(m):
                A[a, b * m + s] = B[b] / B[a]
                if b >= a:
                    A[m + a, b * m + s] = -1
        A[a, nv - 1] = -1
        rhs[m + a] = -1
    c = np.zeros(nv)
    c[-1] = 1
    r = linprog(c, A_ub=A.tocsr(), b_ub=rhs, method="highs")
    return r.fun


for m, h in ((5, 0.5), (10, 0.5), (20, 0.5), (20, 0.25), (40, 0.25), (60, 0.25), (60, 0.15)):
    say("m = %d, h = %.2f: rho = %.4f   (e = %.4f)" % (m, h, rho_star(m, h), np.e))

rng = np.random.default_rng(0)
U = rng.random(10 ** 6)
for F in (0.3, 1.0, 7.0):
    i = np.ceil(np.log(F) - U)
    say("F = %.1f: E[sum of levels]/F = %.4f" % (F, np.mean(np.exp(i + U)) * np.e / (np.e - 1) / F))


def kl_half(p):
    return -0.5 * np.log(4 * p * (1 - p))


m, h, eta = 4, 0.5, 0.01
B = np.exp(h * np.arange(1, m + 1))
g = 1 / (4 * B)
Dm = 1.05 * kl_half(0.8) / g[-1]
D = Dm * eta ** (np.arange(1, m + 1) - m)
s = 1 + np.concatenate([[0], np.cumsum(D)[:-1]])
L = s + D
kap = np.array([[D[i] * g[b] if b >= i else 0.0 for b in range(m)] for i in range(m)])   # alternative i, arm b
for a in range(m):
    act = s < L[a] * (1 - 1e-15)
    act[a + 1:] = False
    r = linprog(np.full(m, 0.25), A_ub=-kap[act] / D[act][:, None], b_ub=-(L[a] - s[act]) / D[act], method="highs")
    say("stage %d: v_a = %.4f, B_a = %.4f, (1 + 2 eta) B_a = %.4f" % (a + 1, r.fun, B[a], (1 + 2 * eta) * B[a]))
x = D[-1] * g[-1]
say("mean of the raised arm in the last alternative: %.4f (> 3/4)" % brentq(lambda p: kl_half(p) - x, 0.5, 1 - 1e-12))
OUT.close()
