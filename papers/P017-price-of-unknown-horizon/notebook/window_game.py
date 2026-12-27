"""Two arms: numerical value of the window game W_2^eta (hence lower estimates of W_2), by multiplicative weights.

The adversary puts weights on pairs (t, v): horizon t in [eta, 1], means (v, -v)/sqrt(t) or (-v, v)/sqrt(t).
Policies ignore the average mean. State at time s, in scale-invariant coordinates: phi = a/s (a = clock of arm 1)
and z = 2U/sqrt(s), U = (X1 (s-a) - X2 a)/s, which is a Brownian motion of clock I = a(s-a)/s under equal means.
Likelihood of (v,-v)/sqrt(t): exp(2 v U/sqrt(t) - 2 v^2 I/t).  Time steps are geometric with ratio exp(h), so the
transition of one step is the same sparse matrix at all times (one per arm; cubic interpolation in phi and z).
Before time s0 = 0.01 eta both arms are pulled equally (at a cost v s0/t) and U = 0 at s0.
For each weight: backward dynamic programming gives the best response, one forward pass gives its risks at all (t, v).
"lower" = largest Bayes value found; "upper" = largest averaged risk over the grid of (t, v).
NOT CERTIFIED: double precision, interpolation, time discretisation, finite grid of (t, v).
Usage: python3 window_game.py h eta nt seconds [grid factor]
"""
import json
import os
import sys
import time
os.environ["OMP_NUM_THREADS"] = os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from scipy.sparse import csr_matrix

h, eta, nt, budget = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
gf = float(sys.argv[5]) if len(sys.argv) > 5 else 1.0
start = time.time()
n = int(round(np.log(1 / (0.01 * eta)) / h))
grid = np.exp(-h * (n - np.arange(n + 1)))                                              # s_0 < ... < s_n = 1
hor = np.array(sorted({int(n + round(np.log(x) / h)) for x in eta ** (np.arange(nt) / max(nt - 1, 1))}))
vs = np.array([0.7, 1.0, 1.3, 1.6, 1.9, 2.3, 2.8, 3.5, 4.5])
T, V = len(hor), len(vs)
P, m = 2 * int(20 * gf) + 1, int(50 * gf)
ang = np.pi * np.arange(P) / (P - 1)
phi = 0.5 * (1 - np.cos(ang))                                                           # finer near 0 and 1
z = np.linspace(-5, 5, 2 * m + 1)
Z = 2 * m + 1
gx, gw = np.polynomial.hermite_e.hermegauss(7)
gw = gw / gw.sum()


def cubic(pos, size):
    """Lagrange cubic interpolation at fractional index pos."""
    i = np.clip(np.floor(pos).astype(int) - 1, 0, size - 4)
    x = pos - i
    w = [-(x - 1) * (x - 2) * (x - 3) / 6, x * (x - 2) * (x - 3) / 2, -x * (x - 1) * (x - 3) / 2, x * (x - 1) * (x - 2) / 6]
    return i, w


def step(arm):
    r = np.exp(h)
    f = np.clip((phi + (r - 1 if arm == 1 else 0)) / r, 0, 1)
    ip, wp = cubic(np.arccos(1 - 2 * f) / np.pi * (P - 1), P)
    sd = 2 * np.sqrt(np.maximum(r * f * (1 - f) - phi * (1 - phi), 0) / r)
    rows, cols, vals = [], [], []
    base = (np.arange(P)[:, None] * Z + np.arange(Z)[None]).ravel()
    for x, p in zip(gx, gw):
        q = np.clip((z[None] / np.sqrt(r) + sd[:, None] * x - z[0]) / (z[1] - z[0]), 0, 2 * m)
        iz, wz = cubic(q, Z)
        for a in range(4):
            for b in range(4):
                rows.append(base); cols.append(((ip + a)[:, None] * Z + iz + b).ravel())
                vals.append((p * wp[a][:, None] * wz[b]).ravel())
    return csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(P * Z, P * Z))


M1, M2 = step(1), step(2)
M1T, M2T = M1.T.tocsr(), M2.T.tocsr()
ZZ, II = np.tile(z, P), np.repeat(phi * (1 - phi), Z)
flip = (np.arange(P)[:, None] * Z + np.arange(Z)[::-1][None]).ravel()
# cost of pulling arm 2 during step i for (t, v), as a function of the number of steps d = hor - i before the horizon
cost = {}
for d in range(1, n + 1):
    x = vs[:, None] * np.exp(-h * d / 2)                                                # v sqrt(s/t)
    cost[d] = (vs[:, None] * np.exp(np.minimum(x * ZZ - 2 * x ** 2 * II, 60)) * np.exp(-h * d) * np.expm1(h)).astype(np.float32)


def solve(w):
    J, one = np.zeros(P * Z), [None] * n
    for i in range(n - 1, -1, -1):
        c2 = sum(w[k] @ cost[hor[k] - i] for k in range(T) if hor[k] > i)
        v1, v2 = c2[flip] + M1 @ J, c2 + M2 @ J
        one[i] = np.where(abs(v1 - v2) < 1e-13, ZZ > 0, v1 < v2)
        J = np.minimum(v1, v2)
    D = np.zeros(P * Z); D[(P // 2) * Z + m] = 1.0
    r = vs[None] * grid[0] / grid[hor][:, None]                                         # equal pulls before s_0
    val = J @ D + (w * r).sum()
    for i in range(n):
        D1, D2 = np.where(one[i], D, 0), np.where(one[i], 0, D)
        mass = D1[flip] + D2
        for k in range(T):
            if hor[k] > i:
                r[k] += cost[hor[k] - i] @ mass
        D = M1T @ D1 + M2T @ D2
    return float(val), r


w = np.ones((T, V)) / (T * V)
avg, tot, low, best_w, it = np.zeros((T, V)), 0.0, 0.0, w, 0
while time.time() - start < budget:
    it += 1
    val, r = solve(w)
    if val > low:
        low, best_w = val, w
    avg += it * r; tot += it                                                            # recent responses count more
    w = w * np.exp(12.0 / np.sqrt(it) * (r - r.max()))
    w = np.maximum(w / w.sum(), 1e-9); w /= w.sum()
up = float((avg / tot).max())
print(f"h={h} eta={eta} horizons={T} grid={P}x{Z} iterations={it} lower={low:.4f} upper={up:.4f} seconds={time.time()-start:.0f}")
json.dump({"h": h, "eta": eta, "horizons": grid[hor].round(4).tolist(), "v": vs.tolist(), "grid": [P, Z], "iterations": it,
           "lower": low, "upper": up, "weights": np.round(best_w, 4).tolist()},
          open(f"{os.path.dirname(os.path.abspath(__file__))}/window_{h}_{eta}_{nt}_{gf}.json", "w"))
