"""Check of prop:short of P020: for T <= K/2 - 1, the policy "visit the arms in a random order, leave an arm at a loss
if its losses are more than a third of its pulls" has regret at most T - T^2/(2K) on every Bernoulli instance.

    python3 short_horizon.py     # under a minute

Random and structured instances (best mean p, a fraction f of arms of mean q, the others of mean u). Prints the
largest value of (mean regret - (T - T^2/(2K))) / standard error, and the probability that an arm is never left,
against the formula (1 - 3d)/(1 - d), d = 1 - p.
"""
import numpy as np


def regret(mu, T, reps, rng):
    """Mean and standard error of the regret: max(mu) T - sum of the means of the arms pulled."""
    K = len(mu)
    order = rng.permuted(np.tile(mu, (reps, 1)), axis=1)
    i, n, x = np.zeros(reps, int), np.zeros(reps, int), np.zeros(reps, int)
    tot, rows = np.zeros(reps), np.arange(reps)
    for _ in range(T):
        m = order[rows, i]
        tot += m
        loss = rng.random(reps) >= m
        n += 1
        x += loss
        leave = loss & (3 * x > n)
        i += leave
        n[leave] = x[leave] = 0
    r = mu.max() * T - tot
    return r.mean(), r.std(ddof=1) / np.sqrt(reps)


if __name__ == "__main__":
    rng = np.random.default_rng(7)
    worst = []
    for K in (22, 60, 200):
        for T in sorted({2, K // 8, K // 4, K // 2 - 1}):
            bound = T - T * T / (2 * K)
            for p in (1.0, 0.99, 0.95, 0.9, 0.8, 0.75, 0.6):
                for q, f in ((0, 0), (0.3, 0.1), (0.5, 0.05), (0.67, 0.03), (0.7, 0.2), (0.9, 0.02), (0.1, 1)):
                    if q > p:
                        continue
                    mu = np.zeros(K)
                    mu[:int(f * (K - 1))] = q
                    mu[-1] = p
                    m, s = regret(mu, T, 3000, rng)
                    worst.append(((m - bound) / max(s, 1e-9), m - bound, K, T, p, q, f))
    worst.sort(reverse=True)
    print("instances", len(worst))
    for w in worst[:6]:
        print("z = %.2f  excess = %.4f  K=%d T=%d p=%.2f q=%.2f f=%.2f" % w)
    for d in (0.02, 0.1, 0.2, 0.25):
        x = np.cumsum(rng.random((40000, 1200)) < d, axis=1)
        ok = (3 * x <= np.arange(1, 1201)).all(1).mean()
        print("d = %.2f  never left: %.4f  formula %.4f" % (d, ok, (1 - 3 * d) / (1 - d)))
