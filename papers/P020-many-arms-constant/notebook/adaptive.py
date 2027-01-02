"""Exploration (double precision, not used in the paper): best worst-case risk of search-then-commit policies
made of line tests, for the background F = delta_0 (known), when the slope may depend on the best arm found.

State (s, B): time explored, best drift found. The adversary fixes M (best arm) and reveals decoys B' < M when
it likes. U(s, B, M) = worst mean cost given that M is not found at time s:
   -dU/ds = 2 a (M - a)_+ (M max(s, e(M)) - U),   a = slope(s, B),   U = M - (1 - s) B when B >= b(s),
   U(s, B, M) >= U(s, B', M) for B < B' < M.
Slope a(s, B) = max(phi(s)/s^{1/3}, lam(s) B); lam = 0 is the policy of the paper, without adaptation.
Usage: python3 adaptive.py (about a minute, 2 processes)."""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import time
import numpy as np
from multiprocessing import Pool
from scipy.optimize import minimize

NS = 90
C = 0.99 * (np.arange(NS + 1) / NS) ** 2.2          # exploration clock
M = np.r_[0.0, np.linspace(0.3, 4.2, 40), np.geomspace(4.6, 40, 16)]
KN = np.linspace(0, 1, 7)


def value(p, adapt):
    x = (np.arange(NS) + 0.5) / NS
    phi = np.abs(np.interp(x, KN, p[:7])) / x ** 0.9
    thr = np.maximum.accumulate((np.abs(np.interp(x, KN, p[7:14])) / x ** 1.8)[::-1])[::-1].copy()
    thr[x * 1.0 >= abs(p[14])] = 0                    # the search ends
    lam = np.abs(np.interp(x, KN, p[15:22])) if adapt else 0 * x
    e = np.array([C[np.argmax(thr <= m)] if (thr <= m).any() else C[-1] for m in M])
    B = M[:, None]
    U = np.where(B <= M, M - (1 - C[-1]) * B, 0)
    for i in range(NS - 1, -1, -1):
        a = np.maximum(phi[i], lam[i] * B)
        q = np.exp(-2 * a * np.maximum(M - a, 0) * (C[i + 1] - C[i]))
        W = q * U + (1 - q) * M * np.maximum(C[i + 1], e)
        W = np.where(B >= thr[i], M - (1 - C[i]) * B, W)
        W = np.where(B < M, W, -1.0)                 # decoys are strictly below M
        U = np.maximum.accumulate(W[::-1], 0)[::-1]
    return U[0][1:]


def run(adapt):
    t0 = time.time()
    p = np.r_[np.full(7, 0.6), np.full(7, 0.5), 0.9, np.full(7, 0.6)]
    f = lambda p, be: (lambda v: v.max() + np.log(np.exp(be * (v - v.max())).mean()) / be)(value(p, adapt))
    best = 9
    for be in (40, 150, 600, 600, 2000, 2000):
        r = minimize(f, p, args=(be,), method="Powell", options=dict(maxiter=3, xtol=1e-3, ftol=1e-5))
        p = r.x
        best = min(best, value(p, adapt).max())
        if time.time() - t0 > 45:
            break
    return adapt, round(best, 4), np.round(p, 3).tolist(), round(time.time() - t0)


if __name__ == "__main__":
    with Pool(2) as pool:
        for o in pool.imap(run, (False, True)):
            print(o, flush=True)
