"""Numerical experiments of P016 (Section sec:examples, Figures fig:fluct, fig:paths, fig:boundary).

K = 2 Bernoulli arms, mean drift. On Bernoulli data every empirical law is carried by {0,1}, and the
least divergence from Ber(p) to a law on [0,1] (or on a grid containing 0 and 1) of mean mu is
kl(p, mu); so every index below is computed exactly, up to the bisection tolerance.

Instances
  INF  (Example ex:informative): nu = (Ber .7, Ber .5), nu' = (Ber .6, Ber .3), L = (.2, .25).
       D_2(c) = (1 - c kl(.3,.45))_+ / kl(.5,.7).
  BND  (Example ex:boundary):    nu = (Ber .7, Ber .5), nu' = (Ber .7, Ber .45), L = (.3, .25).
       mu'_2 = .45 = mu* - L_2: arm 2 is critical; D_2(c) = 1/kl(.5,.7) for every c.

Source strategies (N'_1, N'_2), all size rules
  coin    : N'_1 = 0; N'_2 = floor(30 ln T) with probability 1/2 (prior randomisation), else 0.
  values  : N'_1 = 0; draw n0 = floor(2 ln T) source values of arm 2; stop if their mean is > .3,
            otherwise continue to floor(30 ln T).
  uniform : N'_1 = 0; N'_2 = floor(30 U ln T), U uniform on [0,1] (prior randomisation).
  square  : N'_1 = N'_2 = ceil((ln T)^2)       (at least g(T) ln T).
  double  : N'_1 = N'_2 = floor(2 ln T)         (below g(T) ln T for T > e^2).

Learners (t = number of rounds already played, t >= K; counts and means after round t)
  ucb1   : UCB1, Auer, Cesa-Bianchi, Fischer (2002), Figure 1: mean + sqrt(2 ln t / N).
  klucb  : kl-UCB, Cappe et al. (2013), Algorithm 1, f(t) = ln t + 3 ln ln t (t >= 3).
  kltr   : KL-UCB-Transfer, Prevost et al. (2026), Algorithm 1, delta = ln t' + ln ln t', t' = t + 1.
  minucb : MIN-UCB, Cheung and Lyu (2024), Algorithm 1, V = L, delta_t = 1/(2 K t'^2).
  capped : Capped-Transfer (Algorithm alg:capped), d = mean gap, psi(m) = 0.05 ln(m+1),
           M_t = ceil(sqrt(ln(u v 3))) with u the largest power of 2 below t, sigma_t = 0.01 exp(-psi(M_t)/8),
           g(t) = ln(t v 3), tau_t = 0.2 g(t)^{-1/4}.

Every horizon is a separate experiment (the sizes depend on T). All the experiments of one learner
advance together, one row per run; the numpy generator is seeded by [SEED, learner, quarter of runs].

Usage: python3 simulate.py          -> simulate.txt, then the three figures (about 8 minutes, 4 cores)
       python3 simulate.py --plot   -> the figures from simulate.txt
       python3 simulate.py --only capped -> reruns one learner, keeps the other rows of simulate.txt
       python3 simulate.py --check  -> compares the fast decision rule with the direct indices
"""
import math
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

SEED = 20261225
HORIZONS = [100, 300, 1000, 3000, 10000, 30000, 100000]
RUNS = 200
LEARNERS = ["ucb1", "klucb", "kltr", "minucb", "capped"]
STRATS = ["coin", "values", "uniform", "square", "double"]
INST = {"INF": (np.array([.7, .5]), np.array([.6, .3]), np.array([.2, .25])),
        "BND": (np.array([.7, .5]), np.array([.7, .45]), np.array([.3, .25]))}
INST_OF = {"coin": "INF", "values": "INF", "uniform": "INF", "square": "BND", "double": "BND"}
IT = 26


def kl(p, q):
    q = np.clip(q, 1e-15, 1 - 1e-15)
    with np.errstate(divide="ignore", invalid="ignore"):
        a = np.where(p > 0, p * np.log(np.where(p > 0, p, 1.0) / q), 0.0)
        b = np.where(p < 1, (1 - p) * np.log(np.where(p < 1, 1 - p, 1.0) / (1 - q)), 0.0)
    return a + b


def klplus(p, q):
    return np.where(q > p, kl(p, q), 0.0)


def bisect_up(cost, lo, thr):
    """Largest mu in [lo, 1] with cost(mu) <= thr, cost nondecreasing on [lo, 1], cost(lo) <= thr."""
    hi = np.ones_like(lo)
    for _ in range(IT):
        mid = 0.5 * (lo + hi)
        ok = cost(mid) <= thr
        lo = np.where(ok, mid, lo)
        hi = np.where(ok, hi, mid)
    return lo


def two_sided_index(N, p, Np, pp, ell, thr):
    """max{mu : N kl(p,mu) + Np min_{|mu'-mu| <= ell} kl(pp,mu') <= thr}, -inf if empty: the index of
    Capped-Transfer for the mean gap. The cost is convex in mu; its minimiser is found by bisection
    on the derivative, then the largest feasible mu by bisection above it."""
    def src(mu):
        return np.where(mu - ell > pp, kl(pp, mu - ell), np.where(mu + ell < pp, kl(pp, mu + ell), 0.0))

    def cost(mu):
        return N * kl(p, mu) + Np * src(mu)

    def slope(mu):
        d = N * (mu - p) / np.maximum(mu * (1 - mu), 1e-15)
        a, b = mu - ell, mu + ell
        d = d + np.where(a > pp, Np * (a - pp) / np.maximum(a * (1 - a), 1e-15), 0.0)
        d = d + np.where(b < pp, Np * (b - pp) / np.maximum(b * (1 - b), 1e-15), 0.0)
        return d

    lo, hi = np.zeros_like(p), np.ones_like(p)
    for _ in range(IT):
        mid = 0.5 * (lo + hi)
        neg = slope(mid) < 0
        lo = np.where(neg, mid, lo)
        hi = np.where(neg, hi, mid)
    inside = (np.abs(p - pp) <= ell) | (Np == 0)
    m0 = np.where(inside, p, 0.5 * (lo + hi))
    feas = cost(m0) <= thr
    return np.where(feas, bisect_up(cost, m0, thr), -np.inf)


def sizes(strat, T, mup, rng, R):
    """Source sizes and source sums (R x 2), from the first values of the source stacks."""
    lt = math.log(T)
    big = int(math.floor(30 * lt))
    nmax = max(big, int(math.ceil(lt * lt))) + 1
    X = (rng.random((R, 2, nmax)) < mup[None, :, None]).astype(float)
    n = np.zeros((R, 2), dtype=int)
    if strat == "coin":
        n[:, 1] = np.where(rng.random(R) < 0.5, big, 0)
    elif strat == "values":
        n0 = int(math.floor(2 * lt))
        n[:, 1] = np.where(X[:, 1, :n0].mean(axis=1) > 0.3, n0, big)
    elif strat == "uniform":
        n[:, 1] = np.floor(30 * rng.random(R) * lt).astype(int)
    elif strat == "square":
        n[:, :] = int(math.ceil(lt * lt))
    elif strat == "double":
        n[:, :] = int(math.floor(2 * lt))
    mask = np.arange(nmax)[None, None, :] < n[:, :, None]
    return n.astype(float), (X * mask).sum(axis=2)


def schedule(t):
    """ln(t v 3), M_t, psi(M_t), g(t), sigma_t, tau_t of Capped-Transfer."""
    lt = math.log(max(t, 3))
    M = math.ceil(math.sqrt(math.log(max(2 ** (t.bit_length() - 1), 3))))
    psi = 0.05 * math.log(M + 1)
    return lt, M, psi, lt, 0.01 * math.exp(-psi / 8), 0.2 * lt ** -0.25


def reference(learner, t, N, S, Np, pp, L, s_, thr_):
    """The two indices (R x 2) of kl-UCB, KL-UCB-Transfer or Capped-Transfer, computed directly."""
    p = S / N
    if learner == "klucb":
        return bisect_up(lambda m: N * klplus(p, m), p, thr_)
    if learner == "kltr":
        return bisect_up(lambda m: N * klplus(p, m) + Np * klplus(pp, m - L), np.zeros_like(p), thr_)
    return two_sided_index(N, p, Np, pp, L + s_, thr_)


def negent(p):
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(p > 0, p * np.log(np.maximum(p, 1e-300)), 0.0) + np.where(
            p < 1, (1 - p) * np.log(np.maximum(1 - p, 1e-300)), 0.0)


def choose(learner, t, N, S, Np, pp, hpp, L, s_, thr, rng):
    """The arm of largest index (K = 2) for the three bisection learners. The index v of arm 1 is
    computed by bisection; arm 2 is chosen if a mean above v is feasible for it, which takes one
    evaluation of its cost. Same decision as `reference` (checked by --check)."""
    p = S / N
    hp = negent(p)
    ell = L + s_

    def cost(k, mu):
        q = np.clip(mu, 1e-15, 1 - 1e-15)
        P = p[:, k]
        c = N[:, k] * np.where(q > P, hp[:, k] - P * np.log(q) - (1 - P) * np.log(1 - q), 0.0)
        if learner != "klucb":
            q = np.clip(mu - ell[:, k], 1e-15, 1 - 1e-15)
            P = pp[:, k]
            c = c + Np[:, k] * np.where(q > P, hpp[:, k] - P * np.log(q) - (1 - P) * np.log(1 - q), 0.0)
        return c

    hard = np.zeros(len(p), dtype=bool)
    lo = p[:, 0].copy() if learner != "kltr" else np.zeros(len(p))
    if learner == "capped":         # is the empirical mean feasible, and is the lower drift side idle?
        hard = ((Np > 0) & ((p + ell < pp) | (Np * klplus(pp, p - ell) > thr))).any(axis=1)
    hi = np.ones(len(p))
    for _ in range(IT):
        mid = 0.5 * (lo + hi)
        ok = cost(0, mid) <= thr
        lo = np.where(ok, mid, lo)
        hi = np.where(ok, hi, mid)
    eps = 4.0 ** -(IT // 2) * 4
    above = cost(1, lo + eps) <= thr
    tie = ~above & (cost(1, lo - eps) <= thr)
    arm = np.where(above | (tie & (rng.random(len(p)) < 0.5)), 1, 0)
    if hard.any():
        idx = reference(learner, t, N[hard], S[hard], Np[hard], pp[hard], L[hard], s_[hard], thr)
        best = idx.max(axis=1, keepdims=True)
        arm[hard] = (rng.random(idx.shape) * (idx >= best)).argmax(axis=1)
    return arm


def run(job):
    """All horizons and strategies of one learner, for a quarter of the runs: one row per run, sorted
    by horizon; a row stops at its horizon. A learner does not know its horizon."""
    learner, strats, chunk, check = job
    t0 = time.time()
    rng = np.random.default_rng([SEED, LEARNERS.index(learner), chunk])
    R, K, labels, cols = RUNS // 4, 2, [], []
    for T in HORIZONS if not check else [100, 1000]:
        for st in strats:
            if st == "uniform" and T != 100000:
                continue
            mu, mup, L = INST[INST_OF[st]]
            n, sm = sizes(st, T, mup, rng, R)
            labels.append((learner, st, T))
            cols.append([np.broadcast_to(z, (R, K)) for z in (mu, L)] + [n, sm])
    MU, LL, Np, Sp = (np.concatenate([c[i] for c in cols]) for i in range(4))
    TT = np.repeat([lab[2] for lab in labels], R)
    pp = np.where(Np > 0, Sp / np.maximum(Np, 1), 0.0)
    hpp = negent(pp)
    S, N = np.zeros_like(MU), np.zeros_like(MU)
    differ = total = 0
    for t in range(TT[-1]):                     # t rounds already played
        a = int(np.searchsorted(TT, t, side="right"))          # rows with horizon > t
        rows = np.arange(a, len(TT))
        if t < K:
            arm = np.full(len(rows), t)
        else:
            Na, Sa, npa, ppa, La = N[a:], S[a:], Np[a:], pp[a:], LL[a:]
            p, s_ = Sa / Na, 0.0 * La
            if learner == "capped":
                lt, M, psi, g, sig, tau = schedule(t)
                s_ = np.full_like(La, sig)
            if learner in ("klucb", "kltr", "capped"):
                v = max(t, 3)
                thr = {"klucb": math.log(v) + 3 * math.log(math.log(v)),
                       "kltr": math.log(t + 1) + math.log(math.log(t + 1)),
                       "capped": 0.0}[learner]
                if learner == "capped":
                    thr = lt + 2 * math.log(lt) + (M + 1) * psi
                arm = choose(learner, t, Na, Sa, npa, ppa, hpp[a:], La, s_, thr, rng)
                if check:
                    ref = reference(learner, t, Na, Sa, npa, ppa, La, s_, thr)
                    with np.errstate(invalid="ignore"):
                        clear = np.abs(ref[:, 0] - ref[:, 1]) > 1e-6
                    clear |= np.isinf(ref).any(axis=1) & ~np.isinf(ref).all(axis=1)
                    differ += int((arm != ref.argmax(axis=1))[clear].sum())
                    total += int(clear.sum())
                if learner == "capped":         # an arm with a large source and a low ceiling is dropped
                    low = p - np.sqrt(2 * lt / Na)
                    lead, r = low.argmax(axis=1), np.arange(len(p))
                    drop = (npa >= g * lt) & (np.minimum(ppa + La, 1.0) - tau <= low[r, lead][:, None])
                    drop[r, lead] = False
                    arm = np.where(drop[:, 0], 1, np.where(drop[:, 1], 0, arm))
            else:
                if learner == "ucb1":
                    idx = p + np.sqrt(2 * math.log(t) / Na)
                else:
                    u = t + 1
                    lg = 2 * math.log(2 * u * 2 * K * u * u)
                    tot = Na + npa
                    idx = np.minimum(p + np.sqrt(lg / Na),
                                     (Sa + Sp[a:]) / tot + np.sqrt(lg / tot) + npa / tot * La)
                best = idx.max(axis=1, keepdims=True)
                arm = (rng.random(idx.shape) * (idx >= best)).argmax(axis=1)
        S[rows, arm] += rng.random(len(rows)) < MU[rows, arm]
        N[rows, arm] += 1
    if check:
        return learner, differ, total
    sec = time.time() - t0
    return [(lab, Np[i * R:(i + 1) * R, 1], N[i * R:(i + 1) * R, 1], sec) for i, lab in enumerate(labels)]


K2 = float(kl(np.array(.5), np.array(.7)))
KP2 = float(kl(np.array(.3), np.array(.45)))


def D(strat, c):
    if INST_OF[strat] == "INF":
        return np.maximum(1 - np.asarray(c) * KP2, 0.0) / K2
    return np.full(np.shape(c), 1 / K2)


def exact(strat, T):
    """(E[D_2(N'_2/ln T)], D_2(E[N'_2]/ln T)) for the strategies coin and values, without sampling."""
    lt = math.log(T)
    big, n0 = math.floor(30 * lt), math.floor(2 * lt)
    if strat == "coin":
        small, q = 0, 0.5
    else:
        small = n0
        q = sum(math.comb(n0, i) * .3 ** i * .7 ** (n0 - i) for i in range(n0 + 1) if i / n0 > 0.3)
    return (float(q * D(strat, small / lt) + (1 - q) * D(strat, big / lt)),
            float(D(strat, (q * small + (1 - q) * big) / lt)))


def jobs(check=False, only=None):
    out = []
    for lr in ("capped", "kltr", "klucb", "minucb", "ucb1"):
        if only in (None, lr):
            st = [z for z in STRATS if not (z == "uniform" and lr in ("ucb1", "minucb"))]
            out += [(lr, st, chunk, check) for chunk in range(4)]
    return out


def simulate(only=None):
    t0 = time.time()
    parts = {}
    with Pool(4) as pool:
        for part in pool.imap_unordered(run, jobs(only=only), chunksize=1):
            for lab, n, c, sec in part:
                parts.setdefault(lab, []).append((n, c, sec))
    res = []
    for (lr, st, T), z in parts.items():
        z.sort(key=lambda q: tuple(q[1]))       # the order of the four chunks is made deterministic
        res.append((lr, st, T, np.concatenate([q[0] for q in z]), np.concatenate([q[1] for q in z])))
    if only:                                    # the other learners: rows of the previous output
        for (st, lr, T), z in load()[1].items():
            if lr in LEARNERS and lr != only:
                res.append((lr, st, T, z[:, 0].astype(float), z[:, 1].astype(float)))
    res.sort(key=lambda r: (STRATS.index(r[1]), LEARNERS.index(r[0]), r[2]))
    print("total %.0f s" % (time.time() - t0))
    with open("simulate.txt", "w") as f:
        f.write("# RUNS = %d; SEED = %d\n" % (RUNS, SEED))
        f.write("# strategy learner T mean(N2)/lnT half95 E[D(N'_2/lnT)] D(E N'_2/lnT)\n")
        for lr, st, T, n, c in res:
            lt = math.log(T)
            f.write("%s %s %d %.4f %.4f %.4f %.4f\n" % (
                st, lr, T, c.mean() / lt, 1.96 * c.std(ddof=1) / math.sqrt(len(c)) / lt,
                D(st, n / lt).mean(), float(D(st, n.mean() / lt))))
        f.write("# raw: strategy learner T, then N'_2:N_2 of each run\n")
        for lr, st, T, n, c in res:
            f.write("raw %s %s %d %s\n" % (st, lr, T, " ".join("%d:%d" % z for z in zip(n, c))))


NAMES = {"ucb1": "UCB1", "klucb": "kl-UCB", "kltr": "KL-UCB-Transfer", "minucb": "MIN-UCB",
         "capped": "Capped-Transfer (this paper)"}
# fixed assignment: the colour follows the learner in every figure
COL = {"kltr": "#257de0", "capped": "#f47230", "klucb": "#00b894",
       "ucb1": "#f2a600", "minucb": "#ee7fac"}
MARK = {"ucb1": "s", "klucb": "o", "kltr": "^", "minucb": "D", "capped": "v"}
INK, MUTED, GRID = "#0b0b0b", "#52514e", "#e1e0d9"


def load():
    tab, raw = {}, {}
    for line in open("simulate.txt"):
        if line.startswith("#"):
            continue
        w = line.split()
        if w[0] == "raw":
            raw[(w[1], w[2], int(w[3]))] = np.array([[int(v) for v in z.split(":")] for z in w[4:]])
        else:
            tab.setdefault((w[0], w[1]), []).append([float(v) for v in w[2:]])
    return {k: np.array(sorted(v)) for k, v in tab.items()}, raw


def style(ax):
    ax.grid(True, which="major", color=GRID, lw=.6)
    ax.set_axisbelow(True)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color("#c3c2b7")
    ax.tick_params(colors=MUTED, labelsize=8)


def plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    tab, raw = load()

    def curves(ax, st, learners):
        for lr in learners:
            a = tab[(st, lr)]
            ax.plot(a[:, 0], a[:, 1], color=COL[lr], marker=MARK[lr], ms=5, lw=1.6, label=NAMES[lr])
            ax.fill_between(a[:, 0], np.maximum(a[:, 1] - a[:, 2], 1e-3), a[:, 1] + a[:, 2],
                            color=COL[lr], alpha=.18, lw=0)
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlabel("horizon $T$", color=INK, fontsize=9)
        style(ax)

    fig, axes = plt.subplots(1, 2, figsize=(9.2, 3.3), sharey=True)
    for ax, st, title in zip(axes, ("coin", "values"),
                             ("sizes drawn by a coin", "sizes decided by the source values")):
        curves(ax, st, ("ucb1", "minucb", "klucb", "kltr", "capped"))
        ex = np.array([exact(st, T) for T in HORIZONS])
        ax.plot(HORIZONS, ex[:, 0], color=INK, ls="--", lw=1.4, label=r"$\mathbb{E}[D_2(N'_2/\log T)]$ (this paper)")
        ax.plot(HORIZONS, ex[:, 1], color=INK, ls=":", lw=1.4, label=r"$D_2(\mathbb{E}[N'_2]/\log T)$ (earlier bound)")
        ax.set_title(title, fontsize=9.5, color=INK)
    axes[0].set_ylabel(r"$\mathbb{E}[N_2(T)]/\log T$", color=INK, fontsize=9)
    h, lab = axes[0].get_legend_handles_labels()
    fig.legend(h, lab, loc="lower center", ncol=4, fontsize=7.8, frameon=False)
    fig.tight_layout(rect=(0, .13, 1, 1))
    fig.savefig("fig_fluct.pdf", bbox_inches="tight", pad_inches=.02)

    fig, axes = plt.subplots(1, 3, figsize=(9.2, 2.7), sharey=True)
    lt = math.log(100000)
    for ax, lr in zip(axes, ("klucb", "kltr", "capped")):
        z = raw[("uniform", lr, 100000)] / lt
        ax.scatter(z[:, 0], z[:, 1], s=11, color=COL[lr], alpha=.6, lw=0)
        c = np.linspace(0, 30, 200)
        ax.plot(c, D("uniform", c), color=INK, lw=1.6)
        ax.text(1, 1.2, r"$D_2$", fontsize=9, color=INK)
        ax.set_title(NAMES[lr], fontsize=9.5, color=INK)
        ax.set_xlabel(r"$N'_2/\log T$", color=INK, fontsize=9)
        ax.set_ylim(0, 45)
        style(ax)
    axes[0].set_ylabel(r"$N_2(T)/\log T$, one point per run", color=INK, fontsize=9)
    fig.tight_layout()
    fig.savefig("fig_paths.pdf", bbox_inches="tight", pad_inches=.02)

    fig, axes = plt.subplots(1, 2, figsize=(9.2, 3.3), sharey=True)
    for ax, st, title in zip(axes, ("double", "square"),
                             (r"$N'_2=\lfloor 2\log T\rfloor$, below $g(T)\log T$",
                              r"$N'_2=\lceil(\log T)^2\rceil$, at least $g(T)\log T$")):
        curves(ax, st, ("ucb1", "minucb", "klucb", "kltr", "capped"))
        ax.axhline(1 / K2, color=INK, ls="--", lw=1.4, label=r"$1/\mathcal{K}_{\inf}(\nu_2,\mu^\star)$")
        ax.set_title(title, fontsize=9.5, color=INK)
    axes[0].set_ylabel(r"$\mathbb{E}[N_2(T)]/\log T$", color=INK, fontsize=9)
    h, lab = axes[0].get_legend_handles_labels()
    fig.legend(h, lab, loc="lower center", ncol=4, fontsize=7.8, frameon=False)
    fig.tight_layout(rect=(0, .13, 1, 1))
    fig.savefig("fig_boundary.pdf", bbox_inches="tight", pad_inches=.02)


if __name__ == "__main__":
    os.chdir(os.path.dirname(os.path.abspath(__file__)))
    if "--check" in sys.argv:
        with Pool(4) as pool:
            for lr, differ, total in pool.imap(run, [j for j in jobs(True) if j[0] in (
                    "capped", "kltr", "klucb") and j[2] == 0]):
                print("%s: %d decisions differ from the direct computation, out of %d" % (lr, differ, total))
        sys.exit()
    if "--plot" not in sys.argv:
        simulate(sys.argv[sys.argv.index("--only") + 1] if "--only" in sys.argv else None)
    for st in ("coin", "values"):
        print(st, ["%d: %.2f, %.2f" % ((T,) + exact(st, T)) for T in HORIZONS])
    plot()
