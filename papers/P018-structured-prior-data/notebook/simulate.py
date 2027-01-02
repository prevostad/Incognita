"""Simulations of P018 (structured bandits with prior data).  Run:  python3 simulate.py [shift | horizon | price]
Writes shift.txt, horizon.txt, price.txt, fig_shift.pdf, fig_horizon.pdf, fig_price.pdf.  Fixed seeds, Bernoulli laws,
about three minutes on 4 cores.

Plan-Test-Commit is run with the constant parameters of the paper (w = 100, rho = 1/2): dyadic partition with h = 1
(two cells: the values 0 and 1), Laplace evidence, n0 = ceil(sqrt(log T)), m = min(ceil(w log T), floor(T/K)),
margin r/sqrt(w) in round r, threshold log T.
"""
from multiprocessing import Pool
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.special import gammaln
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

W = 100.0
RHO = 0.5
XI = W ** -0.5
HERE = Path(__file__).resolve().parent


def kl(p, q):
    p = np.asarray(p, float)
    q = np.asarray(q, float)
    with np.errstate(divide="ignore", invalid="ignore"):
        a = np.where(p > 0, p * np.log(p / q), 0.0)
        b = np.where(p < 1, (1 - p) * np.log((1 - p) / (1 - q)), 0.0)
    return a + b


class Model:
    """Finite class: mu (n, K) target means, src (n, J) source means; cells = values 0/1."""

    def __init__(self, mu, src):
        self.mu = np.asarray(mu, float)
        self.src = np.asarray(src, float).reshape(len(self.mu), -1)
        self.best = self.mu.max(axis=1)
        self.K = self.mu.shape[1]
        self.notopt = [self.mu[:, k] < self.best - 1e-12 for k in range(self.K)]
        self.lt = (np.log(self.mu), np.log(1 - self.mu))
        self.ls = (np.log(self.src), np.log(1 - self.src))


def laplace(n, s, l1, l0):
    """log of (Laplace probability of the word / its probability), n values, s ones."""
    return gammaln(s + 1) + gammaln(n - s + 1) - gammaln(n + 2) - s * l1 - (n - s) * l0


def lp(cost, A, rhs, lo, hi):
    """min cost.x, A x >= rhs, lo <= x <= hi, by constraint generation."""
    keep = rhs > A @ lo - 1e-12
    if not keep.any():
        return lo.copy()
    A, rhs = A[keep], rhs[keep]
    work = list({int(np.argmax(rhs - A @ lo))})
    for _ in range(200):
        r = linprog(cost, A_ub=-A[work], b_ub=-rhs[work], bounds=list(zip(lo, hi)), method="highs")
        if r.status != 0:
            return None
        v = rhs - A @ r.x
        i = int(np.argmax(v))
        if v[i] <= 1e-7:
            return r.x
        work.append(i)
    raise RuntimeError("constraint generation")


def value(M, i0, c):
    """V_theta(c) for the finite class (strict set = closed set)."""
    k = int(np.argmax(M.mu[i0]))
    alt = M.notopt[k] & (np.abs(M.mu[:, k] - M.mu[i0, k]) < 1e-12)
    A = kl(M.mu[i0], M.mu[alt])
    rhs = 1 - kl(M.src[i0], M.src[alt]) @ np.asarray(c, float)
    cost = M.best[i0] - M.mu[i0]
    x = lp(cost, A, rhs, np.zeros(M.K), np.full(M.K, 1e4))
    return float(cost @ x), x


def ptc(M, i0, logT, T, sizes, rng, fallback=True):
    """One run; returns (pseudo-regret, outcome)."""
    mu = M.mu[i0]
    gap = M.best[i0] - mu
    K = M.K
    n0 = int(np.ceil(np.sqrt(logT)))
    m = int(min(np.ceil(W * logT), T // K))
    G = np.zeros(len(M.mu))
    for j, nj in enumerate(sizes):
        nj = int(min(nj, m))
        s = rng.binomial(nj, M.src[i0, j])
        G += laplace(nj, s, M.ls[0][:, j], M.ls[1][:, j])
    n = np.full(K, n0)
    s = rng.binomial(n0, mu)
    rnd, plan, kp = 0, None, None
    while True:
        p = s / n
        Lam = G + sum(laplace(n[k], s[k], M.lt[0][:, k], M.lt[1][:, k]) for k in range(K))
        dist = 2 * np.abs(p - M.mu).max(axis=1)
        ih = int(np.argmin(np.where(dist <= RHO, Lam, np.inf))) if (dist <= RHO).any() else int(np.argmin(dist))
        kh = int(np.argmax(M.mu[ih]))
        B = M.notopt[kh]
        if (Lam[B] >= logT).all():
            reg = float(gap @ n)
            if gap[kh] > 0:
                return reg + gap[kh] * (T - n.sum()), "wrong"
            return reg, "commit"
        D = kl(M.mu[ih], M.mu[B])
        if plan is None or (plan == n).all() or kh != kp or (D @ plan + G[B] < (1 + XI / 2) * logT).any():
            rnd += 1
            x = lp(M.best[ih] - M.mu[ih], D, (1 + rnd * XI) * logT - G[B], n.astype(float), np.full(K, float(m)))
            if x is None:
                reg = float(gap @ n)
                if fallback:
                    reg += float(baseline("ucb1", mu, int(T - n.sum()), 1, rng)[0])
                return reg, "fallback"
            plan, kp = np.minimum(np.ceil(x - 1e-9), m).astype(int), kh
        new = np.minimum(plan, 2 * n)
        s = s + rng.binomial(new - n, mu)
        n = new


def kl_(p, q, h):
    """kl(p, q) with h = p log p + (1-p) log(1-p) precomputed, 0 < q < 1."""
    return h - p * np.log(q) - (1 - p) * np.log1p(-q)


def neg_entropy(p):
    q = np.clip(p, 1e-300, 1)
    r = np.clip(1 - p, 1e-300, 1)
    return p * np.log(q) + (1 - p) * np.log(r)


def baseline(name, mu, T, runs, rng, sizes=None, src=None, L=None):
    """UCB1, kl-UCB, KL-UCB-Transfer, MIN-UCB for Bernoulli arms; `runs` runs in parallel; pseudo-regrets."""
    K = len(mu)
    n = np.ones((runs, K))
    s = (rng.random((runs, K)) < mu).astype(float)
    gap = mu.max() - mu
    rows = np.arange(runs)
    if sizes is not None:
        sz = np.asarray(sizes, float)
        ps = np.where(sz > 0, rng.binomial(np.asarray(sizes, int), src, (runs, K)) / np.maximum(sz, 1), 0.0)
        hs = neg_entropy(ps)
    for t in range(K, T):
        lt = np.log(t)
        p = s / n
        if name == "ucb1":
            U = p + np.sqrt(2 * lt / n)
        elif name == "minucb":
            ld = np.log(2 * K * t * t)
            tot = n + sz
            U = np.minimum(p + np.sqrt(2 * ld / n), (s + sz * ps) / tot + np.sqrt(2 * ld / tot) + sz / tot * L)
        else:
            level = lt + (3 if name == "klucb" else 1) * np.log(max(lt, 1.0))
            h = neg_entropy(p)
            lo, hi = p, np.ones_like(p)
            for _ in range(18):
                mid = (lo + hi) / 2
                c = n * kl_(p, np.clip(mid, 1e-12, 1 - 1e-12), h)
                if name == "transfer":
                    q = np.clip(mid - L, 1e-12, 1 - 1e-12)
                    c = c + np.where(mid - L > ps, sz * kl_(ps, q, hs), 0.0)
                ok = c <= level
                lo, hi = np.where(ok, mid, lo), np.where(ok, hi, mid)
            U = lo
        a = np.argmax(U + 1e-6 * rng.random((runs, K)), axis=1)
        n[rows, a] += 1
        s[rows, a] += rng.random(runs) < mu[a]
    return n @ gap


def ossb(mu, T, runs, rng, eps=0.01, gam=0.1):
    """OSSB of Combes, Magureanu and Proutiere (2017, Algorithm 1) for the class of the shift model, without the source;
    `runs` runs in parallel.  The empirical means are projected on the grid.  Every vector of means of the grid is in the
    class, so the programme splits into one constraint per arm: c_k = 1 / kl(mu_k, next value of the grid above the best
    mean), and c_k = 0 for the best arm, or for all arms if the best mean is the largest value of the grid."""
    K, rows = len(mu), np.arange(runs)
    gap = mu.max() - mu
    c = np.zeros((10, 10))                                           # c[i, b]: arm of mean i/10, best mean b/10
    for i in range(1, 10):
        for b in range(i, 9):
            c[i, b] = 1 / kl(i / 10, (b + 1) / 10)
    n = np.ones((runs, K))
    s = (rng.random((runs, K)) < mu).astype(float)
    cnt = np.zeros(runs)
    for t in range(K, T):
        g = np.clip(np.rint(10 * s / n), 1, 9).astype(int)
        best = np.argmax(g, axis=1)
        need = c[g, g[rows, best][:, None]]
        need[rows, best] = 0
        explore = (n < need * (1 + gam) * np.log(t + 1)).any(axis=1)
        cnt += explore
        low = np.argmin(n, axis=1)
        with np.errstate(divide="ignore"):
            track = np.argmin(np.where(need > 0, n / np.where(need > 0, need, 1), np.inf), axis=1)
        a = np.where(explore, np.where(n[rows, low] <= eps * cnt, low, track), best)
        n[rows, a] += 1
        s[rows, a] += rng.random(runs) < mu[a]
    return n @ gap


def job_ossb(a):
    mu, T, runs, seed = a
    return ossb(mu, T, runs, np.random.default_rng(seed))


def job_ptc(a):
    i0, T, sizes, seed, runs = a
    rng = np.random.default_rng(seed)
    M = shift_model()
    return [ptc(M, i0, np.log(T), T, sizes, rng) for _ in range(runs)]


def job(a):
    code, mu, T, runs, seed, sizes, src, L = a
    return baseline(code, mu, T, runs, np.random.default_rng(seed), sizes, src, L)


def shift_model():
    g = np.round(np.arange(0.1, 0.901, 0.1), 10)
    bs = np.round(np.arange(-0.5, 0.501, 0.1), 10)
    A = np.array(np.meshgrid(g, g, g, bs, indexing="ij")).reshape(4, -1).T
    src = A[:, :3] + A[:, 3:]
    ok = ((src > 0.05) & (src < 0.95)).all(axis=1)
    return Model(A[ok, :3], src[ok])


def find(M, mu, src):
    return int(np.argmin(np.abs(M.mu - mu).sum(1) + np.abs(M.src - src).sum(1)))


def ci(v):
    v = np.asarray(v, float)
    return v.mean(), 1.96 * v.std(ddof=1) / np.sqrt(len(v))


def shift():
    out = open(HERE / "shift.txt", "w")

    def say(*a):
        print(*a, flush=True)
        print(*a, file=out, flush=True)

    M = shift_model()
    mu, b = np.array([0.7, 0.5, 0.4]), -0.2
    i0 = find(M, mu, mu + b)
    say("shift model: parameters", len(M.mu), "theta", M.mu[i0], M.src[i0])
    cs = {"none": [0, 0, 0], "suboptimal": [0, 60, 60], "all": [60, 60, 60]}
    for k, c in cs.items():
        v, x = value(M, i0, c)
        say("value", k, c, "V = %.3f" % v, "x =", np.round(x, 2))
    say("continuum, no source: %.3f" % sum((0.7 - m) / kl(m, 0.7) for m in (0.5, 0.4)),
        " suboptimal sources infinite: %.3f" % min((0.7 - m) / kl(m, m + 0.2) for m in (0.5, 0.4)))
    Ts = [300, 1000, 3000, 10000, 30000, 100000]
    runs = 200
    keys = [(key, code, T) for key in ("suboptimal", "all") for code in ("klucb", "ucb1", "transfer", "minucb")
            for T in Ts[::-1]]
    args = [(code, mu, T, runs, [key == "all", len(code), T],
             np.floor(np.array(cs[key], float) * np.log(T)).astype(int), mu + b, 0.5) for key, code, T in keys]
    with Pool(4) as pool:
        base = dict(zip(keys, pool.map(job, args, chunksize=1)))
        pk = [(key, T, q) for key in ("suboptimal", "all") for T in Ts[::-1] for q in range(4)]
        pa = [(i0, T, np.floor(np.array(cs[key], float) * np.log(T)).astype(int), [T, q, key == "all"], runs // 4)
              for key, T, q in pk]
        plan = dict(zip(pk, pool.map(job_ptc, pa, chunksize=1)))
        nk = [(T, q) for T in Ts[::-1] for q in range(4)]            # without the source
        nos = dict(zip(nk, pool.map(job_ptc, [(i0, T, np.zeros(3, int), [T, q, 2], runs // 4) for T, q in nk], chunksize=1)))
        oss = dict(zip(Ts[::-1], pool.map(job_ossb, [(mu, T, runs, [8, T]) for T in Ts[::-1]], chunksize=1)))
    fig, axs = plt.subplots(1, 2, figsize=(9.6, 4.2), sharey=True)
    col = {"Plan-Test-Commit": "#0b6e4f", "kl-UCB": "#2a6fbb", "UCB1": "#8a8a8a",
           "KL-UCB-Transfer": "#d1495b", "MIN-UCB": "#b8860b", "OSSB (no source)": "#7b3fa0",
           "Plan-Test-Commit (no source)": "#0b6e4f"}
    for ax, key in zip(axs, ["suboptimal", "all"]):
        c = np.array(cs[key], float)
        res = {k: [] for k in col}
        for T in Ts:
            r = [z for q in range(4) for z in plan[key, T, q]]
            res["Plan-Test-Commit"].append(ci([a for a, _ in r]))
            say(key, T, "PTC", "%.1f +- %.1f" % res["Plan-Test-Commit"][-1],
                {o: sum(q == o for _, q in r) for o in ("commit", "wrong", "fallback")})
            for nm, code in [("kl-UCB", "klucb"), ("UCB1", "ucb1"), ("KL-UCB-Transfer", "transfer"),
                             ("MIN-UCB", "minucb")]:
                res[nm].append(ci(base[key, code, T]))
                say(key, T, nm, "%.1f +- %.1f" % res[nm][-1])
            r = [z for q in range(4) for z in nos[T, q]]
            res["Plan-Test-Commit (no source)"].append(ci([a for a, _ in r]))
            res["OSSB (no source)"].append(ci(oss[T]))
            if key == "suboptimal":
                say("no source", T, "PTC", "%.1f +- %.1f" % res["Plan-Test-Commit (no source)"][-1],
                    {o: sum(q == o for _, q in r) for o in ("commit", "wrong", "fallback")})
                say("no source", T, "OSSB", "%.1f +- %.1f" % res["OSSB (no source)"][-1])
        for nm in col:
            a = np.array(res[nm])
            ax.plot(Ts, a[:, 0], color=col[nm], marker="s" if "no source" in nm else "o", ms=3, label=nm,
                    ls=":" if nm == "Plan-Test-Commit (no source)" else "-")
            ax.fill_between(Ts, a[:, 0] - a[:, 1], a[:, 0] + a[:, 1], color=col[nm], alpha=0.2, lw=0)
        v, _ = value(M, i0, c)
        ax.plot(Ts, v * np.log(Ts), "k--", lw=1, label=r"$V_\theta\,\log T$")
        ax.set_xscale("log")
        ax.set_yscale("symlog", linthresh=10)
        ax.set_xlabel("horizon $T$")
        ax.set_title({"suboptimal": "source samples of arms 2 and 3", "all": "source samples of all arms"}[key],
                     fontsize=10)
    axs[0].set_ylabel("pseudo-regret")
    fig.tight_layout(rect=(0, 0.13, 1, 1))
    fig.legend(*axs[0].get_legend_handles_labels(), fontsize=8, loc="lower center", ncol=4, frameon=False)
    fig.savefig(HERE / "fig_shift.pdf")
    out.close()


def horizon():
    out = open(HERE / "horizon.txt", "w")

    def say(*a):
        print(*a, flush=True)
        print(*a, file=out, flush=True)

    # three scenarios: value at horizons T and T^2 with the same source, and convergence at large log T
    H = Model([[0.6, 0.4, 0.3], [0.6, 0.9, 0.85], [0.6, 0.4, 0.7]], [[0.5], [0.5], [0.8]])
    k21, k31, k32, ks = kl(0.4, 0.9), kl(0.3, 0.85), kl(0.3, 0.7), kl(0.5, 0.8)
    r2, r3 = 0.2 / k21, 0.3 / k31
    say("three scenarios: kappa21 %.4f kappa31 %.4f kappa32 %.4f kappa' %.4f" % (k21, k31, k32, ks))
    say("r2 %.4f r3 %.4f rho %.4f" % (r2, r3, 1 / (1 / (r3 - r2) + 2 / r2)),
        "V at c kappa'=1: %.4f, at 1/2: %.4f" % (value(H, 0, [1 / ks])[0], value(H, 0, [0.5 / ks])[0]))
    fig, axs = plt.subplots(1, 2, figsize=(9.6, 3.4))
    u = np.linspace(0, 1.2, 121)
    X = np.array([value(H, 0, [a / ks])[1] for a in u])
    axs[0].plot(u, X[:, 1], color="#d1495b", label="arm 2")
    axs[0].plot(u, X[:, 2], color="#2a6fbb", label="arm 3")
    axs[0].plot(u, X @ [0, 0.2, 0.3], "k--", lw=1, label=r"value $V_\theta(c)$")
    axs[0].set_xlabel(r"source information per $\log T$: $c\,\kappa_1^\prime(\theta,\vartheta_2)$")
    axs[0].set_ylabel(r"optimal pulls per $\log T$")
    axs[0].legend(fontsize=8)
    Ls = np.array([10, 20, 40, 80, 160, 320, 640, 1280, 2560])
    for a, colr in ((0.5, "#0b6e4f"), (1.0, "#b8860b")):
        rng = np.random.default_rng(7)
        pts = []
        for L in Ls:
            r = [ptc(H, 0, float(L), np.inf, [int(np.ceil(a * L / ks))], rng, fallback=False) for _ in range(400)]
            bad = sum(o != "commit" for _, o in r)
            m_, h_ = ci([q / L for q, o in r if o == "commit"])
            pts.append((m_, h_))
            say("three scenarios, c kappa'=%.1f, log T = %d: exploration regret/log T %.3f +- %.3f, not committed %d/400"
                % (a, L, m_, h_, bad))
        pts = np.array(pts)
        axs[1].plot(Ls, pts[:, 0], color=colr, marker="o", ms=3, label=r"Plan-Test-Commit, $c\,\kappa_1^\prime=%.1f$" % a)
        axs[1].fill_between(Ls, pts[:, 0] - pts[:, 1], pts[:, 0] + pts[:, 1], color=colr, alpha=0.2, lw=0)
        axs[1].axhline(value(H, 0, [a / ks])[0], color=colr, ls="--", lw=1)
    axs[1].set_xscale("log")
    axs[1].set_ylim(0, None)
    axs[1].set_xlabel(r"$\log T$")
    axs[1].set_ylabel(r"exploration regret $/\log T$")
    axs[1].legend(fontsize=8)
    fig.tight_layout()
    fig.savefig(HERE / "fig_horizon.pdf")
    out.close()


LOGN = 10.0 ** 6      # kappa' N' = LOGN: the source excludes vartheta_2 exactly up to log T = LOGN


SCEN = ([[0.6, 0.4, 0.3], [0.6, 0.9, 0.85], [0.6, 0.4, 0.7]], [[0.5], [0.5], [0.8]])   # three scenarios, theta = row 0
GAP = np.array([0.2, 0.3])                                           # gaps of arms 2, 3


def epochs(L0, L1):
    Ls = [L0]
    while Ls[-1] * (1 + 1 / W) <= L1:
        Ls.append(Ls[-1] * (1 + 1 / W))
    return np.array(Ls)


def missing(Ls):
    """missing evidence b_u(theta, .) against vartheta_1, vartheta_2, margin zeta = L^(-1/4), size N' = LOGN / kappa'"""
    return np.stack([(1 + Ls ** -0.25) * Ls, (1 + Ls ** -0.25) * Ls - np.minimum(LOGN, W * Ls * kl(0.5, 0.8))], axis=1)


def explicit_path(Ls):
    """The path of Step 2 of the proof of the lemma on Gamma_d: z_u = integral of p_{j(y)} dy / y over [c_1, e c_u]."""
    more = epochs(Ls[0], 8 * Ls[-1])
    k = kl(SCEN[0][0], np.array(SCEN[0][1:]))[:, 1:]
    b = np.maximum.accumulate(np.maximum(missing(more), 0), axis=0)
    x3 = b[:, 1] / k[1, 1]                                           # arm 3 for vartheta_2, then arm 2 for vartheta_1
    p = np.stack([np.maximum(b[:, 0] - x3 * k[0, 1], 0) / k[0, 0], x3], axis=1)
    c = p @ GAP
    assert (np.diff(c) > 0).all() and c[-1] > np.e * c[len(Ls) - 1]
    top = np.minimum(np.append(c[1:], np.inf)[None, :], np.e * c[:len(Ls), None])
    return np.log(np.maximum(top / c[None, :], 1)) @ p


def anytime(L0, L1, seed, path):
    """Anytime Plan-Test-Commit in the three scenarios, source frozen, two cells, w = 100, with the given path for
    theta (one point per epoch; the estimate is theta in every epoch, so the averages play no role).  Returns the
    exploration regret at the end of the epochs.  Raises an error if an estimate is wrong or if UCB1 is needed."""
    rng = np.random.default_rng(seed)
    M = Model(*SCEN)
    N = int(np.ceil(LOGN / kl(0.5, 0.8)))
    n, s = np.zeros(3, dtype=np.int64), np.zeros(3, dtype=np.int64)
    src = [0, 0]                                                     # source samples used, number of ones

    def upto(target):
        nonlocal n, s
        new = np.maximum(n, np.ceil(target).astype(np.int64))
        s = s + rng.binomial(new - n, M.mu[0])
        n = new

    out = []
    for L, z in zip(epochs(L0, L1), path):
        m = int(np.ceil(W * L))
        assert (n[1:] <= m).all() and (z <= m).all()
        k = min(N, m)
        src = [k, src[1] + rng.binomial(k - src[0], 0.5)]
        upto(np.full(3, np.sqrt(L)))
        if np.argmin(np.abs(s / n - M.mu).max(axis=1)) != 0:
            raise RuntimeError("wrong estimate")
        upto(np.array([m, z[0], z[1]]))
        lam = laplace(k, src[1], M.ls[0][:, 0], M.ls[1][:, 0])
        lam = lam + sum(laplace(n[k], s[k], M.lt[0][:, k], M.lt[1][:, k]) for k in range(3))
        if not (lam[1:] >= L).all():
            raise RuntimeError("UCB1 needed")
        out.append(n[1:] @ GAP)
    return np.array(out)


def job_any(a):
    return anytime(*a)


def job_known(a):
    L, seed = a
    H = Model([[0.6, 0.4, 0.3], [0.6, 0.9, 0.85], [0.6, 0.4, 0.7]], [[0.5], [0.5], [0.8]])
    rng = np.random.default_rng(seed)
    N = int(np.ceil(LOGN / kl(0.5, 0.8)))
    r = [ptc(H, 0, float(L), np.inf, [N], rng, fallback=False) for _ in range(50)]
    return [q / L for q, o in r if o == "commit"]


def job_restart(seed):
    """Restarts at the horizons T_0^(2^i) (Besson and Kaufmann 2018, Remark 8) of Plan-Test-Commit, each time without the
    past online observations: exploration regrets of the runs with log-horizons 1e4 * 2^i."""
    H = Model(*SCEN)
    rng = np.random.default_rng([9, seed])
    N = int(np.ceil(LOGN / kl(0.5, 0.8)))
    r = [ptc(H, 0, 1e4 * 2.0 ** i, np.inf, [N], rng, fallback=False) for i in range(13)]
    assert all(o == "commit" for _, o in r)
    return [q for q, _ in r]


def best_path(need):
    """Three scenarios: the least ratio beta of a path of pulls (x_2, x_3) that is nondecreasing and brings the evidence
    need[i] at every horizon i, by linear programming, and such a path (the one of least total ratio)."""
    t, a = np.array([0.6, 0.4, 0.3]), np.array([[0.6, 0.9, 0.85], [0.6, 0.4, 0.7]])
    k = kl(t, a)[:, 1:]                                              # divergences of arms 2, 3 against the alternatives
    gap, m = GAP, len(need)
    V = np.array([linprog(gap, A_ub=-k, b_ub=-q, method="highs").fun for q in need])
    A, b = [], []
    for i in range(m):
        for q in range(2):
            r = np.zeros(2 * m + 1)
            r[2 * i:2 * i + 2] = -k[q]
            A.append(r)
            b.append(-need[i, q])
            if i:
                r = np.zeros(2 * m + 1)
                r[2 * i - 2 + q], r[2 * i + q] = 1, -1
                A.append(r)
                b.append(0)
        r = np.zeros(2 * m + 1)
        r[2 * i:2 * i + 2], r[-1] = gap, -V[i]
        A.append(r)
        b.append(0)
    A, c = np.array(A), np.zeros(2 * m + 1)
    c[-1] = 1
    beta = linprog(c, A_ub=A, b_ub=b, method="highs").fun
    c = np.append(np.outer(1 / V, gap).ravel(), 0)
    x = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * (2 * m) + [(0, beta * (1 + 1e-9))], method="highs").x
    return beta, x[:-1].reshape(m, 2)


YS = (-0.05, 0.22, -0.25, 0.12, -0.08, 0.0, 0.08)                                              # shifts of the labels of the figure


def price():
    out = open(HERE / "price.txt", "w")

    def say(*a):
        print(*a, flush=True)
        print(*a, file=out, flush=True)

    H = Model([[0.6, 0.4, 0.3], [0.6, 0.9, 0.85], [0.6, 0.4, 0.7]], [[0.5], [0.5], [0.8]])
    ks = kl(0.5, 0.8)
    runs = 40
    grid = np.exp(np.linspace(np.log(0.1), np.log(20), 12)) * LOGN
    with Pool(4) as pool:
        a = (1e4, 2.01e7)
        Ls = epochs(*a)
        beta, best = best_path(missing(Ls) / LOGN)
        r = [pool.map(job_any, [(*a, [5, q], z) for q in range(runs)], chunksize=2)
             for z in (best * LOGN, explicit_path(Ls))]
        kn = pool.map(job_known, [(L, [6, q]) for q, L in enumerate(grid)], chunksize=1)
        rs = np.array(pool.map(job_restart, range(50), chunksize=2))
    V = np.array([value(H, 0, [LOGN / ks / L])[0] for L in Ls])
    say("runs %d, epochs %d" % (runs, len(Ls)))
    keep = Ls >= 0.1 * LOGN
    x, v = Ls[keep] / LOGN, V[keep]
    shown = []
    for name, q in zip(("best path", "explicit path"), r):
        R = (np.array(q) / Ls)[:, keep]
        shown.append(R[0])
        for i in range(0, len(x), 25):
            say("%s, log T / (kappa' N') = %.3f: V %.4f, anytime (mean of the runs) %.4f, ratio %.3f"
                % (name, x[i], v[i], R[:, i].mean(), R[:, i].mean() / v[i]))
        say("%s, ratio to V: largest %.3f, smallest %.3f, mean over the epochs %.3f (all runs)"
            % (name, (R / v).max(), (R / v).min(), (R / v).mean()))
    say("least ratio of a path that has the margins of the simulation, to the values with these margins: %.4f" % beta)
    a = np.array([ci(z) for z in kn])
    for L, z, q in zip(grid, a, kn):
        say("known horizon, log T / (kappa' N') = %.3f: %.4f +- %.4f (%d commits of 50)" % (L / LOGN, z[0], z[1], len(q)))
    fine = np.exp(np.linspace(np.log(0.1), np.log(20), 600)) * LOGN
    v0, vf = value(H, 0, [0])[0], np.array([value(H, 0, [LOGN / ks / L])[0] for L in fine])
    started = 1 + (fine[:, None] > 1e4 * 2.0 ** np.arange(13)[None, :]).sum(1)      # runs begun before the round e^L
    rst = np.array([rs[:, :i].sum(1).mean() for i in started]) / fine
    say("restarts, ratio to V: largest %.3f, smallest %.3f; at log T / (kappa' N') = %.3f: %.4f (V %.4f)"
        % ((rst / vf).max(), (rst / vf).min(), fine[np.argmax(rst / vf)] / LOGN, rst[np.argmax(rst / vf)],
           vf[np.argmax(rst / vf)]))
    say("value without the source: %.4f" % v0)
    # Least ratio without margins.  The grid must contain 1, where the source becomes insufficient, and be fine after it.
    # On a grid the programme gives a lower bound of the least ratio over all horizons.  For an upper bound, interpolate the
    # path linearly: the needs and the cost of the value are linear between 0, 1, 1.79... and infinity, so the ratio can only
    # increase in the one interval of the grid that contains 1.79, at most by the growth of the cost there.
    g = np.concatenate([np.exp(np.linspace(np.log(0.01), 0, 300))[:-1], np.linspace(1, 3, 1000)[:-1],
                        np.exp(np.linspace(np.log(3), np.log(20), 300))])
    need = np.stack([g, np.maximum(g - 1, 0)], axis=1)
    beta, _ = best_path(need)
    cost = np.array([y * value(H, 0, [1 / ks / y])[0] for y in g])
    say("least ratio of a monotone sufficient path, no margins (linear programme, %d horizons): at least %.4f; "
        "largest growth of the cost of the value between two horizons: before 1 %.4f, in [1, 3] %.4f, after 3 %.4f"
        % (len(g), beta, *[(cost[1:] / cost[:-1])[q].max() for q in (g[1:] <= 1, (g[1:] > 1) & (g[1:] <= 3), g[1:] > 3)]))
    sweep = np.unique(np.concatenate([np.exp(np.linspace(np.log(0.1), np.log(20), 40)), np.arange(0.8, 3.55, 0.1)]))
    with Pool(4) as pool:                                            # ratios of the learner that knows T, finer grid
        kf = pool.map(job_known, [(y * LOGN, [10, q]) for q, y in enumerate(sweep)], chunksize=1)
    for y, q in zip(sweep, kf):
        v1 = value(H, 0, [1 / ks / y])[0]
        say("known horizon, finer grid, log T / (kappa' N') = %.3f: ratio to V %.3f (sd %.3f, %d commits of 50)"
            % (y, np.mean(q) / v1, np.std(q, ddof=1) / v1, len(q)))
    fig, ax = plt.subplots(figsize=(6.4, 3.9))
    ax.plot(fine / LOGN, rst, color="#b8860b", lw=1.6)
    ax.plot(x, np.full(len(x), v0), color="#7b3fa0", ls="-.", lw=1.4)
    ax.plot(x, np.e * v, color="#555555", ls=":", lw=1.4)
    ax.plot(x, shown[1], color="#d1495b", lw=2)
    ax.plot(x, shown[0], color="#2a6fbb", lw=2)
    ax.plot(grid / LOGN, a[:, 0], color="#0b6e4f", lw=2, marker="o", ms=4)
    ax.fill_between(grid / LOGN, a[:, 0] - a[:, 1], a[:, 0] + a[:, 1], color="#0b6e4f", alpha=0.2, lw=0)
    ax.plot(x, v, "k--", lw=1.2)
    for y, t in ((np.e * v[-1] + YS[0], r"$e\,V_\theta(c_T)$"), (shown[1][-1] + YS[3], "explicit path"),
                 (shown[0][-1] + YS[4], "best path"),
                 (a[-1, 0] + YS[1], "known $T$"), (v[-1] + YS[2], r"$V_\theta(c_T)$"),
                 (rst[-1] + YS[5], "restarts"), (v0 + YS[6], "no source")):
        ax.annotate(t, (x[-1], y), xytext=(5, 0), textcoords="offset points", va="center", fontsize=9)
    ax.set_xscale("log")
    ax.set_xlim(0.1, 45)
    ax.set_xticks([0.1, 1, 10])
    ax.set_xticklabels(["0.1", "1", "10"])
    ax.set_ylim(0, 3.4)
    ax.set_xlabel(r"$\log T\,/\,(\kappa_1^\prime(\theta,\vartheta_2)\,N^\prime)$")
    ax.set_ylabel(r"exploration regret $/\log T$")
    for q in ("top", "right"):
        ax.spines[q].set_visible(False)
    fig.tight_layout()
    fig.savefig(HERE / "fig_price.pdf")
    out.close()


if __name__ == "__main__":
    for name, f in (("shift", shift), ("horizon", horizon), ("price", price)):
        if len(sys.argv) == 1 or name in sys.argv[1:]:
            f()
