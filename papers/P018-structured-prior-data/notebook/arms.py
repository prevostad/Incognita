"""Price of an unknown horizon for a given number d = K - 1 of suboptimal arms.

Geometric form: points p_1, ..., p_m of R_+^d with nondecreasing costs c_i = |p_i|_1. A buyer chooses
z_1 <= ... <= z_m (coordinatewise) with z_i in conv{p_j : j >= i} + R_+^d and |z_i|_1 <= beta c_i.
The least beta is a linear programme; we maximise it over the points by a random local search.
usage: python3 arms.py [d] [m] [seconds]
"""
import sys
import time
import numpy as np
from multiprocessing import Pool
from scipy.optimize import linprog


def price(p):
    """Least beta for the points p (m x d), sorted by cost."""
    m, d = p.shape
    c = p.sum(1)
    pairs = [(i, j) for i in range(m) for j in range(i, m)]
    nz, nl = m * d, len(pairs)
    n = nz + nl + 1
    rows, rhs = [], []
    for i in range(m):
        for k in range(d):                       # sum_j lam_ij p_jk <= z_ik
            r = np.zeros(n)
            r[i * d + k] = -1
            for q, (a, j) in enumerate(pairs):
                if a == i:
                    r[nz + q] = p[j, k]
            rows.append(r); rhs.append(0)
            if i:                                # z_{i-1} <= z_i
                r = np.zeros(n)
                r[(i - 1) * d + k], r[i * d + k] = 1, -1
                rows.append(r); rhs.append(0)
        r = np.zeros(n)
        r[i * d:(i + 1) * d], r[-1] = 1, -c[i]
        rows.append(r); rhs.append(0)
    eq = np.zeros((m, n))
    for q, (a, j) in enumerate(pairs):
        eq[a, nz + q] = 1
    cost = np.zeros(n)
    cost[-1] = 1
    s = linprog(cost, A_ub=np.array(rows), b_ub=rhs, A_eq=eq, b_eq=np.ones(m), method="highs")
    return s.fun if s.status == 0 else -1.0


def search(a):
    seed, d, m, seconds = a
    rng = np.random.default_rng(seed)
    end = time.time() + seconds
    best, arg = -1, None
    while time.time() < end:
        c = np.exp(np.cumsum(rng.exponential(0.5, m)))
        q = rng.dirichlet(np.full(d, 0.4), m)
        v, step = price(q * c[:, None]), 0.5
        while step > 1e-4 and time.time() < end:
            ok = False
            for _ in range(25):
                lc = np.log(c) + step * rng.normal(size=m) * (rng.random(m) < 0.5)
                lc = np.maximum.accumulate(lc)
                qq = np.abs(q + step * rng.normal(size=q.shape) * (rng.random(q.shape) < 0.5))
                qq[qq < 0.3 * step] = 0
                if (qq.sum(1) == 0).any():
                    continue
                qq /= qq.sum(1, keepdims=True)
                w = price(qq * np.exp(lc)[:, None])
                if w > v + 1e-9:
                    v, c, q, ok = w, np.exp(lc), qq, True
            if not ok:
                step /= 2
        if v > best:
            best, arg = v, q * (c / c[0])[:, None]
    return best, arg


if __name__ == "__main__":
    d, m = int(sys.argv[1]), int(sys.argv[2])
    sec = float(sys.argv[3]) if len(sys.argv) > 3 else 40
    with Pool(4) as pool:
        out = pool.map(search, [(s, d, m, sec) for s in range(4)])
    b, p = max(out, key=lambda t: t[0])
    print(f"d = {d}, m = {m}: best price {b:.5f}  (all seeds {[round(o[0], 4) for o in out]})")
    print(np.round(p, 3).tolist())
