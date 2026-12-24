"""Simulation of the section "Numerical experiments" of P013 (W16).

Instance (laws on [0,1] with densities, no drift: nu'_k = nu_k, d = TV, L_1 = L_2 = 0.11):
  nu_1 = 0.8 U[0.45,0.55] + 0.2 U[0.95,1]                    (mean 0.595)
  nu_2 = 0.98 U[0.45,0.55] + 0.01 U[0,0.1] + 0.01 U[0.9,1]   (mean 0.5)
Source sizes N'_k = floor(c log T) for both arms.

Learners (exploration rate delta_t = log(t v 3) + log log(t v 3); arms 1..K first, then the
largest index computed at the end of round t, ties broken at random):
  klucb : empirical KL-UCB on [0,1] (Cappe et al. 2013): sup{mu : N K_inf(hat nu, mu) <= delta}
  kltr  : KL-UCB-Transfer on [0,1] (Prevost et al. 2026):
          sup{mu : N K_inf(hat nu, mu) + N' K_inf(hat nu', mu - L) <= delta}
  rtv   : the rounded learner of P013 with h = 1/2: every observation (source and target) is
          rounded at random to {0,1/2,1} with the hat functions, then the index of
          KL-UCB-TV-Transfer on S = {0,1/2,1} (P002, Definition 5.1; code p002_index.py, a copy
          of P002's notebook/calculs/sim.py) is used.
K_inf on [0,1] by the dual formula of Honda and Takemura (2010):
  K_inf(F, mu) = max_{0 <= lam <= 1/(1-mu)} E_F log(1 - lam (X - mu)),  for m(F) < mu < 1,
computed on the empirical law with the samples binned to a resolution 1e-3 (bins of width 1e-3,
value = the bin centre), for speed; the maximisation in lam is a golden-section search.

Usage: python3 sim13.py ALGO C T RUNS SEED -> one line per run: algo c seed then N_2(t) at the
checkpoints CHECK.
"""
import sys
import numpy as np
from p002_index import Index

L = 0.11
CHECK = [10, 20, 50, 100, 200, 300, 500, 1000, 2000, 3000]
BINS = np.linspace(0.0005, 0.9995, 1000)


def draw(k, rng, size):
    u = rng.random(size)
    v = rng.random(size)
    if k == 0:
        return np.where(u < 0.8, 0.45 + 0.1 * v, 0.95 + 0.05 * v)
    return np.where(u < 0.98, 0.45 + 0.1 * v, np.where(u < 0.99, 0.1 * v, 0.9 + 0.1 * v))


def rnd(x, rng):
    """Randomised rounding to {0,1/2,1} (index 0,1,2) with the hat functions."""
    j = np.floor(2 * x).astype(int)
    j = np.minimum(j, 1)
    frac = 2 * x - j
    return j + (rng.random(np.shape(x)) < frac)


def kinf(w, mu):
    """K_inf(F, mu) for F = sum w_i delta_{BINS_i} (w a probability vector)."""
    m = w @ BINS
    if mu <= m:
        return 0.0
    if mu >= 1:
        return np.inf
    P = w > 0
    x, p = BINS[P], w[P]
    f = lambda lam: p @ np.log1p(-lam * (x - mu))
    lo, hi = 0.0, (1 - 1e-12) / (1 - mu)
    g = (np.sqrt(5) - 1) / 2
    a, b = hi - g * (hi - lo), lo + g * (hi - lo)
    fa, fb = f(a), f(b)
    for _ in range(40):
        if fa >= fb:
            hi, b, fb = b, a, fa
            a = hi - g * (hi - lo); fa = f(a)
        else:
            lo, a, fa = a, b, fb
            b = lo + g * (hi - lo); fb = f(b)
    return max(fa, fb, 0.0)


def emp_index(w, n, w2, n2, delta, transfer):
    def G(mu):
        v = n * kinf(w, mu)
        if transfer and n2 > 0:
            v += n2 * kinf(w2, mu - L)
        return v
    lo, hi = 0.0, 1.0 - 1e-9
    if G(lo) > delta:
        return -np.inf
    for _ in range(25):
        mid = 0.5 * (lo + hi)
        if G(mid) <= delta:
            lo = mid
        else:
            hi = mid
    return lo


def rate(t):
    t = max(t, 3)
    return np.log(t) + np.log(np.log(t))


def run(algo, c, T, seed):
    rng = np.random.default_rng(seed)
    K = 2
    n2 = int(np.floor(c * np.log(T)))
    src = [draw(k, rng, n2) for k in range(K)]
    N = np.zeros(K, int)
    out = []
    if algo == 'rtv':
        srcw = [np.bincount(rnd(src[k], rng), minlength=3) / max(n2, 1) for k in range(K)]
        cnt = [np.zeros(3) for _ in range(K)]
        idx = [Index('tv', L) for _ in range(K)]
    else:
        srcw = [np.bincount(np.minimum((src[k] * 1000).astype(int), 999), minlength=1000) / max(n2, 1)
                for k in range(K)]
        cnt = [np.zeros(1000) for _ in range(K)]
    for t in range(1, T + 1):
        if t <= K:
            a = t - 1
        else:
            d = rate(t - 1)
            if algo == 'rtv':
                U = np.array([idx[k].solve(N[k], cnt[k] / N[k], n2, srcw[k], d) for k in range(K)])
            else:
                U = np.array([emp_index(cnt[k] / N[k], N[k], srcw[k], n2, d, algo == 'kltr')
                              for k in range(K)])
            best = np.flatnonzero(U >= U.max() - 1e-9)
            a = int(rng.choice(best))
        x = draw(a, rng, 1)
        if algo == 'rtv':
            cnt[a][rnd(x, rng)[0]] += 1
        else:
            cnt[a][min(int(x[0] * 1000), 999)] += 1
        N[a] += 1
        if t in CHECK:
            out.append(N[1])
    return out


if __name__ == '__main__':
    algo, c, T, runs, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    for i in range(runs):
        print(algo, c, seed + i, *run(algo, c, T, seed + i), flush=True)
