"""The price of insuring a linear structure: value of the programme of cor:structure, and a check of its two sides.

Five Bernoulli arms, means theta_k in [p, 1-p]; trusted set H = {theta_k = w0 + w1 z_k} (arms on a line).
Requirement 0 on H, b outside. The value is
    min sum_k gap_k x_k,  x_k >= (1-b)/kl(theta_k, theta*),  sum_k x_k kl(theta_k, h_k) >= 1 for h in H with the
    same law of the best arm and another best arm.
Check 1: the value computed from the definition (all alternatives in a fine random and structured sample of
         [p,1-p]^5) agrees with the reduced programme.
         The best arm must be pulled often (its pulls are free): 40 log T times is not enough for the margin 0.1,
         because scenarios that lower the best arm a little are then not rejected; 2000 log T times is.
Check 2: with the plan (plus margin) the log-likelihood ratios of the trusted alternatives exceed log T and the
         others (1-b) log T, with a frequency that tends to one.

Run: python3 linear.py  (a few seconds; writes linear.txt)
"""
import math
import os

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
P = 0.05
Z = np.array([0.0, 0.25, 0.5, 0.75, 1.0])
W0, W1 = 0.3, 0.3
THETA = W0 + W1 * Z            # 0.3, 0.375, 0.45, 0.525, 0.6
BEST = 4
STAR = THETA[BEST]
GAP = STAR - THETA
SUB = [k for k in range(5) if k != BEST]


def kl(a, b):
    return a * np.log(a / b) + (1 - a) * np.log((1 - a) / (1 - b))


def trusted(n=20001):
    """Linear scenarios with the law of the best arm unchanged and another best arm: slope < 0 around z = 1."""
    slope = -np.linspace(1e-9, 1, n)
    h = STAR + slope[:, None] * (Z - Z[BEST])
    return h[(h.min(axis=1) >= P) & (h.max(axis=1) <= 1 - P)]


def solve(rows, rhs):
    res = linprog(GAP[SUB], A_ub=-rows, b_ub=-rhs, method="highs")
    return res.fun, res.x


def reduced(b):
    h = trusted()
    rows = np.vstack([kl(THETA[SUB], h[:, SUB]), np.diag(kl(THETA[SUB], STAR))])
    return solve(rows, np.concatenate([np.ones(len(h)), np.full(4, 1 - b)]))


def full(b, rng, n=100000):
    """Programme over a sample of all the alternatives in the cube (outside H), and the trusted ones."""
    h = trusted()
    u = rng.uniform(P, 1 - P, (n, 5))
    near = np.repeat(THETA[None], 4 * 200, axis=0)
    for i, k in enumerate(SUB):
        near[200 * i:200 * (i + 1), k] = STAR + np.geomspace(1e-7, 0.3, 200)
    u = np.vstack([u, near])
    u[:, BEST] = STAR
    u = u[u[:, SUB].max(axis=1) > STAR]
    rows = np.vstack([kl(THETA[SUB], h[:, SUB]), kl(THETA[SUB], u[:, SUB])])
    return solve(rows, np.concatenate([np.ones(len(h)), np.full(len(u), 1 - b)]))[0]


def rejected(b, log_t, runs, rng, free):
    """Frequency with which the plan (with margin 0.1, best arm pulled free*log T times) rejects every wrong scenario."""
    _, x = reduced(b)
    count = np.zeros(5)
    count[SUB] = x + 0.1 * (1 + x)
    count[BEST] = free
    n = np.ceil(count * log_t).astype(int)
    mean = rng.binomial(n, THETA, (runs, 5)) / n
    grid = np.linspace(P, 1 - P, 181)
    # trusted scenarios with a best arm other than BEST: slope <= 0, any level at z = 1
    lev, sl = np.meshgrid(grid, np.linspace(0, -0.9, 181))
    h = lev.ravel()[:, None] + sl.ravel()[:, None] * (Z - 1)
    h = h[(h.min(axis=1) >= P) & (h.max(axis=1) <= 1 - P)]
    ok = np.zeros(runs, bool)
    for r in range(runs):
        m = np.clip(mean[r], 1e-12, 1 - 1e-12)
        def lik(q):
            return (n * (m * np.log(q) + (1 - m) * np.log(1 - q))).sum(axis=-1)
        top = lik(THETA)            # lower bound of the mixture up to o(log T)
        inside = (top - lik(h) > log_t).all()
        # outside H: the closest wrong scenario raises one arm k to the level of arm BEST (common value q)
        out = True
        for k in SUB:
            best = -np.inf
            for q in np.linspace(P, 1 - P, 361):
                c = np.clip(m, P, 1 - P).copy()
                c[k], c[BEST] = max(c[k], q), min(c[BEST], q)
                best = max(best, lik(c))
            out &= top - best > (1 - b) * log_t
        ok[r] = inside and out
    return ok.mean()


def main():
    rng = np.random.default_rng(20270101)
    lr = float((GAP[SUB] / kl(THETA[SUB], STAR)).sum())
    lin = reduced(1.0)[0]
    lines = [f"means {THETA.tolist()}; KL-UCB constant {lr:.3f}; linear constant {lin:.3f}"]
    for b in (0.0, 0.25, 0.5, 0.75, 0.9, 1.0):
        v, x = reduced(b)
        w = full(b, rng)
        lo, hi = max(lin, (1 - b) * lr), (1 - b) * lr + b * lin
        lines.append(f"b={b}: value {v:.3f} (from the definition {w:.3f}); bounds [{lo:.3f}, {hi:.3f}]; "
                     f"x = {np.round(x, 2).tolist()}")
    for b, free in ((0.5, 40), (0.5, 2000), (0.75, 2000)):
        for e in (10, 100, 1000, 10000):
            lines.append(f"b={b}, log T={e}, best arm {free} log T times: plan with margin 0.1 rejects all wrong "
                         f"scenarios with frequency {rejected(b, e, 40, rng, free):.2f}")
    out = "\n".join(lines)
    print(out)
    with open(os.path.join(HERE, "linear.txt"), "w") as f:
        f.write(out + "\n")


if __name__ == "__main__":
    main()
