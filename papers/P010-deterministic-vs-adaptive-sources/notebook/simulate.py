"""Numerical experiments of P010, version 2 (run: python3 simulate.py; about half a minute on four cores).

Instance of the paper's example with K=2, L=(0.2,0.2): w=(1-max L)/4=0.2, nu_1=nu'_1=Ber(0.8),
nu_2=nu'_2=delta_{0.6}. Algorithms (each pulls arm 1, then arm 2, then the smallest index of maximal U_k(t)):
  BC-UCB      the block-capped UCB of the paper (Algorithm 1), exactly as defined;
  UCB1        Auer, Cesa-Bianchi, Fischer (2002), index mean + sqrt(2 log t / N);
  KL-UCB      Cappe et al. (2013), Algorithm 3 (empirical KL-UCB) with the level log t + log log t of their
              Theorem 2: sup{mu : N_k(t) K_inf(emp. law, mu) <= log t + log log t};
  KL-UCB-Tr   KL-UCB-Transfer, Prevost et al. (2026), Section 5.2: the same index and level, with the source
              term N'_k K_inf(emp. source law, mu - L_k) added to the left-hand side.
K_inf is that of the laws on [0,1], computed exactly on the data of this instance: the empirical laws are
on {0,1} for arm 1 (K_inf = kl) and a Dirac mass for arm 2 (K_inf(delta_x, mu) = log((1-x)/(1-mu))).
kl-UCB (Cappe et al. 2013, Section 6.1), whose index replaces K_inf by kl(emp. mean, mu), is run with the
same level for the output file only (erratum E1: version 1 plotted it under the name KL-UCB).

Sources: (det) deterministic sizes n=(300,300); (game) the prior bandit game of Theorem 4.2(c).
Under (game) the source sizes are astronomically large (polynomial in T of high degree), so the source
cannot be drawn: BC-UCB reads only the sizes and the last b_t values of each arm. Those of arm 1 are all
zero on the event G of probability >= 1-exp(-T), and we simulate on G. Those of arm 2 are all 0.6, so its
cap is 1 or +infinity according to its size; we take +infinity (either way its index exceeds the cap 0.4 of
arm 1). All runs of one algorithm are simulated together, with vectors over the runs.
"""
import math
import os
from multiprocessing import Pool
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

T = 10_000
RUNS = 1000
SEED = 20261228
L = (0.2, 0.2)
W = (1 - max(L)) / 4
MU = (1 - W, 1 - 2 * W)
N_SOURCE = 300
GRID = np.unique(np.logspace(0, math.log10(T), 40).astype(int))
BISECTIONS = 40


def kl(p, q):
    """Bernoulli divergence, for arrays p in [0,1] and q in [0,1]; kl(p,1) = +infinity for p < 1."""
    q = np.clip(q, 1e-15, 1 - 1e-15)
    with np.errstate(divide="ignore", invalid="ignore"):
        a = np.where(p > 0, p * np.log(p / q), 0.0)
        b = np.where(p < 1, (1 - p) * np.log((1 - p) / (1 - q)), 0.0)
    return a + b


def kinf_ber(mean, mu):
    """K_inf on [0,1] of an empirical law on {0,1} of this mean."""
    return np.where(mu <= mean, 0.0, kl(mean, mu))


def kinf_dirac(x, mu):
    """K_inf on [0,1] of the Dirac mass at x < 1."""
    return np.where(mu <= x, 0.0, np.log((1 - x) / np.maximum(1 - mu, 1e-300)))


def sup_level(f, lo, level):
    """sup{mu in [lo,1] : f(mu) <= level}, for f nondecreasing with f(lo) = 0, by bisection."""
    a, b = lo.copy(), np.ones_like(lo)
    top = f(b) <= level
    for _ in range(BISECTIONS):
        c = (a + b) / 2
        ok = f(c) <= level
        a = np.where(ok, c, a)
        b = np.where(ok, b, c)
    return np.where(top, 1.0, a)


def run(alg, source, rng, runs):
    """Counts of arm 2 at the rounds of GRID, one row per run."""
    if source == "det":
        src1 = (rng.random((runs, N_SOURCE)) < MU[0]).astype(float)
        src_mean1 = src1.mean(axis=1)
        tail1 = np.cumsum(src1[:, ::-1], axis=1)  # tail1[:, m-1] = sum of the last m source values
    n1 = np.ones(runs)          # rounds 1 and 2: each arm once
    n2 = np.ones(runs)
    s1 = (rng.random(runs) < MU[0]).astype(float)
    out = np.zeros((runs, T))
    out[:, 1] = 1
    for t in range(2, T):       # indices at the end of round t, used at round t+1
        m1, x2 = s1 / n1, np.full(runs, MU[1])
        level = math.log(t) + math.log(math.log(t))
        if alg in ("UCB1", "BC-UCB"):
            u1 = m1 + np.sqrt(2 * math.log(t) / n1)
            u2 = x2 + np.sqrt(2 * math.log(t) / n2)
            if alg == "BC-UCB":
                if source == "det":
                    b = math.ceil(math.log(t) / W**2)
                    assert b <= N_SOURCE
                    u1 = np.minimum(u1, tail1[:, b - 1] / b + L[0] + W)
                    u2 = np.minimum(u2, MU[1] + L[1] + W)
                else:
                    u1 = np.minimum(u1, L[0] + W)
        elif alg == "KL-UCB":
            u1 = sup_level(lambda q: n1 * kinf_ber(m1, q), m1, level)
            u2 = sup_level(lambda q: n2 * kinf_dirac(x2, q), x2, level)
        elif alg == "kl-UCB":
            u1 = sup_level(lambda q: n1 * kl(m1, q), m1, level)
            u2 = sup_level(lambda q: n2 * kl(x2, q), x2, level)
        elif alg == "KL-UCB-Tr":
            u1 = sup_level(lambda q: n1 * kinf_ber(m1, q) + N_SOURCE * kinf_ber(src_mean1, q - L[0]),
                           np.minimum(m1, src_mean1 + L[0]), level)
            u2 = sup_level(lambda q: n2 * kinf_dirac(x2, q) + N_SOURCE * kinf_dirac(x2, q - L[1]),
                           x2, level)
        else:
            raise ValueError(alg)
        first = u1 >= u2        # ties: smallest index
        r = rng.random(runs) < MU[0]
        s1 += first & r
        n1 += first
        n2 += ~first
        out[:, t] = n2
    return out[:, GRID - 1]


def job(args):
    alg, source, seed = args
    return run(alg, source, np.random.default_rng(seed), RUNS)


def simulate():
    cases = [("BC-UCB", "det"), ("UCB1", "det"), ("KL-UCB", "det"), ("KL-UCB-Tr", "det"),
             ("BC-UCB", "game"), ("kl-UCB", "det")]
    res = {}
    seeds = np.random.SeedSequence(SEED).spawn(len(cases))
    print(f"T = {T}, {RUNS} runs, seed {SEED}, source sizes ({N_SOURCE},{N_SOURCE}) for det")
    with Pool(4) as pool:
        results = pool.map(job, [(alg, src, seed) for (alg, src), seed in zip(cases, seeds)], chunksize=1)
    for (alg, src), x in zip(cases, results):
        res[f"{alg}_{src}"] = np.array([x.mean(axis=0), x.std(axis=0, ddof=1) / math.sqrt(RUNS)])
        print(f"{alg:10s} {src:5s} E N_2(T) = {x[:, -1].mean():8.2f} "
              f"(sd {x[:, -1].std(ddof=1):.2f}, standard error {res[f'{alg}_{src}'][1, -1]:.2f})", flush=True)
    np.savez(os.path.join(HERE, "results.npz"), grid=GRID, runs=RUNS, **res)


def figure():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    res = np.load(os.path.join(HERE, "results.npz"))
    ink, muted = "#191919", "#666666"
    # key: (color, line style, legend, end label, vertical shift of the end label in points)
    curves = {
        "BC-UCB_game": ("#257de0", (0, (1, 1.2)), "BC-UCB, prior game of Theorem 4.2(c)", "BC-UCB, game", 0),
        "BC-UCB_det": ("#257de0", "-", "BC-UCB, fixed sizes", "BC-UCB, fixed", -6),
        "UCB1_det": ("#f47230", (0, (4, 4)), "UCB1 (source ignored)", "UCB1", 6),
        "KL-UCB_det": ("#008a17", (0, (6, 2, 1, 2)), "KL-UCB (source ignored)", "KL-UCB", 0),
        "KL-UCB-Tr_det": ("#6a4ce2", (0, (3, 1.5)), "KL-UCB-Transfer, fixed sizes", "KL-UCB-Transfer", 0),
    }
    plt.rcParams.update({"font.size": 9, "text.color": ink, "axes.labelcolor": muted,
                         "xtick.color": muted, "ytick.color": muted, "axes.edgecolor": "#c2c2c2"})
    fig, ax = plt.subplots(figsize=(6.6, 3.7))
    x = res["grid"]
    keep = x >= 2
    for key, (color, ls, label, end, dy) in curves.items():
        mean, se = res[key]
        ax.plot(x[keep], mean[keep], color=color, linestyle=ls, linewidth=1.6, label=label)
        ax.fill_between(x[keep], (mean - 2 * se)[keep], (mean + 2 * se)[keep], color=color, alpha=0.2, linewidth=0)
        ax.annotate(end, (x[-1], mean[-1]), xytext=(5, dy), textcoords="offset points", va="center",
                    fontsize=8, color=ink)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(2, T)
    ax.set_xlabel("round t")
    ax.set_ylabel("mean number of pulls of arm 2")
    ax.grid(True, which="major", color="#e7e7e7", linewidth=0.6)
    ax.set_axisbelow(True)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    ax.legend(fontsize=7.5, loc="upper left", frameon=False)
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig_counts.pdf"), metadata={"CreationDate": None})


if __name__ == "__main__":
    simulate()
    figure()
