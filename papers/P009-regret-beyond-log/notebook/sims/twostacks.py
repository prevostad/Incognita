"""Exact representation of the counts of a frozen index policy with K = 2 arms (Gaussian, unit variance).

For a frozen index I_k(n) = mean of the first n rewards of arm k + beta(n) (MA-3, KL-UCB-switch, MOSS), two arms,
the optimal arm b with mean 0 and the other arm a with mean -Delta,
    E N_a(T) = 1 + sum_{x=2}^{T-1} P( m(x-1) - Delta > m'(T-x) ),                                        (*)
where m(n) := min_{k <= n} (Zbar_k + beta(k)) is the running minimum of the centred index of one stack
(Zbar_k: mean of k standard normals) and m' an independent copy.  (*) is the reduction of the paper
(Lemma lem:reduction) together with its converse for two arms: {A_a(x) >= M_b(T-x)} contains {N_a(T) >= x}
and is contained in it up to ties (piste G7 of the project, Theorem G7.1 (b)); ties have probability 0 for
Gaussian rewards.  The law of m(n) does not depend on Delta: one family of laws gives E N_a(T) for every gap.

The laws of m(n), for the n needed by (*) on a grid of x, are estimated from R independent stacks (importance
sampling of banditlib, so that the rare deep minima are seen often), as weighted histograms of bin width h,
each normalised by its total weight (self-normalised estimate).
The sum over x is a trapezoidal rule on a grid of x (every x <= 60, then ratio 1.02), whose monotone bracket
is also returned.  Every pair of stacks is used, so the noise is much smaller than for direct simulations.
"""
import math
import numpy as np
import banditlib as bl

Y_LO, Y_HI, H = -2.5, 5.0, 0.0005
NB = int(round((Y_HI - Y_LO) / H))


def x_grid(T, n_exact=60, ratio=1.02):
    xs = list(range(2, min(n_exact, T - 1) + 1))
    x = float(xs[-1])
    while xs[-1] < T - 1:
        x = max(x * ratio, xs[-1] + 1)
        xs.append(min(int(round(x)), T - 1))
    return np.array(sorted(set(xs)), dtype=np.int64)


def needed_ns(T, xs):
    return np.array(sorted(set((xs - 1).tolist()) | set((T - xs).tolist())), dtype=np.int64)


def run_stacks(T, K, algs, runs, seed, ns, hist, block=400, use_is=True):
    """Adds to hist (len(algs), len(ns), NB) the weighted histograms of m(n), n in ns, over the stacks `runs`."""
    runs = np.asarray(runs)
    R = len(runs)
    betas = [bl.bonus_table(T, K, a) for a in algs]
    key = bl.stack_keys(seed, runs, np.zeros_like(runs))
    theta_r, n_r = bl.is_draw(seed, runs, T, use_is)
    pi, theta, nn = bl.is_components(T)
    if not use_is:
        pi, theta, nn = np.array([1.0]), np.array([0.0]), np.array([0], dtype=np.int64)
    comp_n = nn[1:]
    S_at = np.zeros((R, len(pi)))          # S_{n_i} once n >= n_i
    pos = {int(n): j for j, n in enumerate(ns)}
    S = np.zeros(R)
    mins = [np.full(R, np.inf) for _ in algs]
    for n0 in range(0, T, block):
        n1 = min(T, n0 + block)
        narr = np.arange(n0 + 1, n1 + 1)
        z = bl.normal_from_keys(key[:, None], narr[None, :])
        z -= theta_r[:, None] * (narr[None, :] <= n_r[:, None])
        Sb = S[:, None] + np.cumsum(z, axis=1)
        S = Sb[:, -1].copy()
        for i, ni in enumerate(comp_n, start=1):
            if n0 < ni <= n1:
                S_at[:, i] = Sb[:, ni - n0 - 1]
        zbar = Sb / narr[None, :]
        cps = [n for n in range(n0 + 1, n1 + 1) if n in pos]
        if cps:
            cols = np.array([n - n0 - 1 for n in cps])
            # IS weight at each checkpoint n: uses S_{min(n, n_i)}
            ps = np.empty((R, len(cps), len(pi)))
            for i in range(1, len(pi)):
                ni = nn[i]
                ps[:, :, i] = np.where(np.array(cps)[None, :] >= ni, S_at[:, i][:, None], Sb[:, cols])
            ps[:, :, 0] = 0.0
            # for n < n_i the exponent uses n in place of n_i
            acc = np.full((R, len(cps)), pi[0])
            cpa = np.array(cps)
            for i in range(1, len(pi)):
                m_i = np.minimum(cpa, nn[i])[None, :]
                e = -theta[i] * ps[:, :, i] - m_i * theta[i] ** 2 / 2.0
                acc += pi[i] * np.exp(np.minimum(e, 700.0))
            wcp = 1.0 / acc
        for j, beta in enumerate(betas):
            idx = zbar + beta[narr][None, :]
            m = np.minimum(np.minimum.accumulate(idx, axis=1), mins[j][:, None])
            mins[j] = m[:, -1].copy()
            if cps:
                vals = m[:, cols]
                b = np.clip(np.floor((vals - Y_LO) / H).astype(np.int64), 0, NB - 1)
                flat = b + (np.arange(len(cps)) * NB)[None, :]
                hc = np.bincount(flat.ravel(), weights=wcp.ravel(), minlength=len(cps) * NB)
                rows = np.array([pos[n] for n in cps])
                hist[j, rows, :] += hc.reshape(len(cps), NB)


def counts_from_hist(T, xs, ns, hist_alg, R, deltas):
    """E N_a(T) for every gap in `deltas`, from the weighted histograms of one algorithm (R stacks).
    Returns (EN, EN_lo, EN_hi): trapezoidal value and monotone bracket."""
    pos = {int(n): j for j, n in enumerate(ns)}
    Lfft = 1 << int(math.ceil(math.log2(2 * NB)))
    F = {}

    def fft_of(n):
        if n not in F:
            h = hist_alg[pos[n]].astype(np.float64)
            F[n] = np.fft.rfft(h / h.sum(), Lfft)          # self-normalised law of m(n)
        return F[n]

    deltas = np.asarray(deltas, dtype=np.float64)
    j0 = np.floor(deltas / H).astype(np.int64)
    f = deltas / H - j0
    P = np.zeros((len(xs), len(deltas)))
    for i, x in enumerate(xs):
        a = fft_of(int(x - 1))
        b = fft_of(int(T - x))
        c = np.fft.irfft(a * np.conj(b), Lfft)[:NB]          # c[j] = P(D = j h), j >= 0 (D := m - m')
        c = np.maximum(c, 0.0)
        tail = np.concatenate([np.cumsum(c[::-1])[::-1], [0.0]])   # tail[j] = sum_{j' >= j} c[j']
        jj = np.minimum(j0, NB - 2)
        P[i] = tail[np.minimum(jj + 2, NB)] + (1.0 - f ** 2 / 2.0) * c[jj + 1] + ((1.0 - f) ** 2 / 2.0) * c[jj]
    P = np.minimum(P, 1.0)
    dx = np.diff(xs).astype(np.float64)[:, None]
    trap = ((P[:-1] + P[1:]) / 2.0 * dx).sum(axis=0) + (P[0] + P[-1]) / 2.0
    lo = (P[1:] * dx).sum(axis=0) + P[0]
    hi = (P[:-1] * dx).sum(axis=0) + P[-1]
    return 1.0 + trap, 1.0 + lo, 1.0 + hi


def gap_grid(T, K, per_decade=24, lo_factor=0.4):
    lo = lo_factor * math.sqrt(K / T)
    m = int(math.ceil(per_decade * math.log10(1.0 / lo)))
    return np.unique(np.concatenate([np.logspace(math.log10(lo), 0.0, m + 1),
                                     [1.0 / math.log(T), 3.0 / math.log(T)]]))


def two_stack_campaign(T, K, algs, R, seed, batches=8, chunk=4000, deltas=None, log=print, use_is=True):
    """Batches of R / batches stacks; returns the estimate from all stacks and the batch estimates."""
    xs = x_grid(T)
    ns = needed_ns(T, xs)
    if deltas is None:
        deltas = gap_grid(T, K)
    per = R // batches
    total = np.zeros((len(algs), len(ns), NB), dtype=np.float32)
    batch_est = {a: [] for a in algs}
    r0 = 0
    for bidx in range(batches):
        hb = np.zeros_like(total)
        for c0 in range(0, per, chunk):
            runs = np.arange(r0 + c0, r0 + min(per, c0 + chunk))
            run_stacks(T, K, algs, runs, seed, ns, hb, use_is=use_is)
        r0 += per
        for j, a in enumerate(algs):
            batch_est[a].append(counts_from_hist(T, xs, ns, hb[j], per, deltas)[0])
        total += hb
        log(f"  T={T} batch {bidx + 1}/{batches} done")
    out = {"deltas": deltas, "xs": xs, "R": per * batches}
    for j, a in enumerate(algs):
        en, lo, hi = counts_from_hist(T, xs, ns, total[j], per * batches, deltas)
        be = np.array(batch_est[a])
        out[a] = {"EN": en, "EN_lo": lo, "EN_hi": hi,
                  "EN_se": be.std(axis=0, ddof=1) / math.sqrt(batches), "EN_batches": be}
    return out
