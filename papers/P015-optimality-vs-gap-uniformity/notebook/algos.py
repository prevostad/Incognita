"""P015: the batched learners of the experiments, vectorised over the runs. Gaussian rewards, variance 1.

Rewards are drawn batch by batch: given the counts of a batch, the batch mean of an arm pulled m times is
N(mu, 1/m), independent of the past (the actions of a batch only depend on the previous batches).

NAP(beta, omega): exactly the definition of the paper (dyadic blocks included).
TS: batched Thompson sampling, Algorithm 1 of Kalkanli-Ozgur (2021): prior N(0, 1) on each mean, posterior
     frozen at the batch ends.
BaSE: Algorithm 1 of Gao, Han, Ren, Zhou (2019) on the imposed grid; it knows the last batch end T. gamma = 1 as in
     their experiments.
UCB: the asymptotically optimal UCB index of Lattimore-Szepesvari (Algorithm 6, f(t) = 1 + t log^2 t), means
     frozen at the batch ends, counts updated at every round; simulated round by round.
"""
import numpy as np


class State:
    """Batch statistics: total counts, total means, and the dispersion W = 1/2 sum m (batch mean - total mean)^2."""

    def __init__(self, mu, runs, rng):
        self.mu = np.asarray(mu, float)
        self.K = len(mu)
        self.runs = runs
        self.rng = rng
        self.N = np.zeros((runs, self.K))
        self.mean = np.zeros((runs, self.K))
        self.disp = np.zeros((runs, self.K))

    def add(self, m):
        m = np.asarray(m, float)
        y = self.mu + self.rng.standard_normal(m.shape) / np.sqrt(np.maximum(m, 1))
        n = self.N + m
        with np.errstate(divide="ignore", invalid="ignore"):
            self.disp += np.where((m > 0) & (self.N > 0),
                                  0.5 * self.N * m / np.maximum(n, 1) * (y - self.mean) ** 2, 0.0)
            self.mean = np.where(m > 0, (self.N * self.mean + m * y) / np.maximum(n, 1), self.mean)
        self.N = n


def first_batch(K, size):
    m = np.full(K, size // K)
    m[: size % K] += 1
    return m


def nap_targets(st, x, s, beta, omega):
    """Targets T_{l,a}(s) of the non-leaders, and the leader; s is one number."""
    r = np.arange(st.runs)
    lead = np.argmax(st.mean, axis=1)
    W = st.disp.sum(axis=1)
    N, M = st.N, st.mean
    best = np.zeros_like(N)
    for b in range(st.K):
        H = N * N[:, [b]] / (N + N[:, [b]])
        best = np.maximum(best, 0.5 * H * np.maximum(M[:, [b]] - M, 0) ** 2)
    E = W[:, None] + best
    ls = np.log(s)
    Nb, Mb = N[r, lead][:, None], M[r, lead][:, None]
    H = N * Nb / (N + Nb)
    sep = 0.5 * H * (Mb - M) ** 2

    def net(b, lam):
        return np.exp(np.maximum(lam * ls - E, 0) / b)

    def plan(b, lam):
        # b H bud_+ / ((1 + b) sep - bud)_+, with 0/0 = 0 and c/0 = infinity, capped by N max(log s, 1)^2
        bud = np.maximum(lam * x * ls - (1 + b) * W, 0)[:, None]
        den = (1 + b) * sep - bud
        form = np.where(bud == 0, 0.0, np.where(den > 0, b * H * bud / np.where(den > 0, den, 1), np.inf))
        return np.minimum(form, N * max(ls, 1.0) ** 2)

    target = np.maximum.reduce([net(beta, (1 + omega / 4) * x), plan(beta, (1 + omega) * x),
                                net(0.5, 0.5 - omega / 8), plan(0.5, 0.5)])
    return lead, np.minimum(target, s / (4 * st.K))


def nap(mu, grid, runs, rng, beta, omega):
    """Counts at the batch ends, shape (runs, len(grid), K)."""
    st = State(mu, runs, rng)
    out = np.zeros((runs, len(grid), st.K))
    st.add(np.tile(first_batch(st.K, int(grid[0])), (runs, 1)))
    out[:, 0] = st.N
    for l in range(1, len(grid)):
        x = np.log(float(grid[l - 1])) / np.log(float(grid[l - 2])) if l >= 2 else 1.0
        lo, hi = float(grid[l - 1]), float(grid[l])
        cur = st.N.copy()
        i = int(np.floor(np.log2(lo))) + 1          # first block (2^{i-1}, 2^i] met after round lo
        r = np.arange(runs)
        while lo < hi:
            s = 2.0 ** i
            end = min(s, hi)
            left = np.full(runs, end - lo)
            lead, T = nap_targets(st, x, s, beta, omega)
            for a in range(st.K):
                need = np.where(lead == a, 0.0, np.maximum(np.ceil(T[:, a] - cur[:, a]), 0.0))
                k = np.minimum(need, left)
                cur[:, a] += k
                left -= k
            cur[r, lead] += left
            lo, i = end, i + 1
        st.add(cur - st.N)
        out[:, l] = st.N
    return out


def ts(mu, grid, runs, rng):
    from scipy.stats import norm
    assert len(mu) == 2
    st = State(mu, runs, rng)
    out = np.zeros((runs, len(grid), 2))
    st.add(np.tile(first_batch(2, int(grid[0])), (runs, 1)))
    out[:, 0] = st.N
    for l in range(1, len(grid)):
        n = int(grid[l] - grid[l - 1])
        post = st.N * st.mean / (1 + st.N)
        sd = np.sqrt((1 / (1 + st.N)).sum(axis=1))
        p = norm.cdf((post[:, 1] - post[:, 0]) / sd)
        k = rng.binomial(n, p)
        st.add(np.stack([n - k, k], axis=1))
        out[:, l] = st.N
    return out


def base(mu, grid, runs, rng, gamma=1.0):
    """Two arms. The active arms are pulled in turn; at an end before T an arm is eliminated when its mean is below
    the other one by sqrt(gamma log(2T) / n), n the smallest count; the last batch pulls the active arm of largest mean."""
    assert len(mu) == 2
    st = State(mu, runs, rng)
    out = np.zeros((runs, len(grid), 2))
    st.add(np.tile(first_batch(2, int(grid[0])), (runs, 1)))
    out[:, 0] = st.N
    alone = np.full(runs, -1)                       # the remaining arm, or -1 when both are active
    for l in range(1, len(grid)):
        n = int(grid[l] - grid[l - 1])
        gap = st.mean[:, 1] - st.mean[:, 0]
        best = (gap > 0).astype(int)
        out_now = np.abs(gap) >= np.sqrt(gamma * np.log(2 * float(grid[-1])) / st.N.min(axis=1))
        alone = np.where((alone < 0) & (out_now | (l == len(grid) - 1)), best, alone)
        both = first_batch(2, n)
        m1 = np.where(alone < 0, both[1], np.where(alone == 1, n, 0))
        st.add(np.stack([n - m1, m1], axis=1))
        out[:, l] = st.N
    return out


def ucb(mu, grid, runs, rng):
    """Two arms (written without fancy indexing, for speed)."""
    assert len(mu) == 2
    st = State(mu, runs, rng)
    out = np.zeros((runs, len(grid), 2))
    st.add(np.tile(first_batch(2, int(grid[0])), (runs, 1)))
    out[:, 0] = st.N
    for l in range(1, len(grid)):
        n1 = st.N[:, 1].copy()
        m0, m1 = st.mean[:, 0], st.mean[:, 1]
        for t in range(int(grid[l - 1]) + 1, int(grid[l]) + 1):
            w = np.sqrt(2 * np.log(1 + t * np.log(t) ** 2))
            n1 += m1 + w / np.sqrt(n1) > m0 + w / np.sqrt(t - 1 - n1)
        st.add(np.stack([grid[l] - n1, n1], axis=1) - st.N)
        out[:, l] = st.N
    return out


def power_grid(t1, x, horizon):
    g = [t1]
    while True:
        n = int(np.ceil(g[-1] ** x)) if g[-1] < 1e15 else float(g[-1]) ** x
        if n > horizon:
            return g
        g.append(n)
