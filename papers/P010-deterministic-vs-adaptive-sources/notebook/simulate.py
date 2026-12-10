"""Numerical experiments of P010 (run: python3 simulate.py; about one minute).

Instance of Example 1 with K=2, L=(0.2,0.2): w=(1-max L)/4=0.2, nu_1=nu'_1=Ber(0.8),
nu_2=nu'_2=delta_{0.6}. Algorithms:
  BC-UCB      the block-capped UCB of the paper (Algorithm 1), exactly as defined;
  UCB1        Auer, Cesa-Bianchi, Fischer (2002), index mean + sqrt(2 log t / N);
  KL-UCB      Cappe et al. (2013), Bernoulli kl index, level log t + log log t;
  KL-UCB-Tr.  KL-UCB-Transfer of Prevost et al. (2026), K_inf computed exactly on the
              data of this instance (laws on {0,1} for arm 1, Dirac for arm 2).
Sources: (det) deterministic sizes n=(300,300); (game) the prior bandit game of Theorem 4.2(c).
Under (game) the source sizes are astronomically large (polynomial in T of high degree), so
the source cannot be drawn: BC-UCB reads only N'_1 and the last m_t values of arm 1, which are
all zero on the event G of probability >= 1-exp(-T); we simulate on G (exact for BC-UCB up to
an event of probability exp(-T)). The source-ignoring UCB1 and KL-UCB are unaffected by the source.
"""
import math
import os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

T = 10_000
RUNS = 50
L = (0.2, 0.2)
W = (1 - max(L)) / 4
MU = (1 - W, 1 - 2 * W)
GRID = np.unique(np.logspace(0, math.log10(T), 40).astype(int))


def kl(p, q):
    p = min(max(p, 1e-12), 1 - 1e-12)
    q = min(max(q, 1e-12), 1 - 1e-12)
    return p * math.log(p / q) + (1 - p) * math.log((1 - p) / (1 - q))


def kinf(mean, support01, mu):
    """K_inf on [0,1] of an empirical law: Bernoulli-type (values in {0,1}) or a Dirac."""
    if mu <= mean:
        return 0.0
    if mu >= 1:
        return math.inf
    if support01:
        return kl(mean, mu)
    return math.log((1 - mean) / (1 - mu))


def sup_level(f, lo, level):
    """sup{mu in [lo,1]: f(mu) <= level} for f nondecreasing, by bisection."""
    a, b = lo, 1.0
    if f(b) <= level:
        return 1.0
    for _ in range(40):
        c = (a + b) / 2
        if f(c) <= level:
            a = c
        else:
            b = c
    return a


def run(alg, source, rng):
    sums = np.zeros(2)
    cnt = np.zeros(2, dtype=int)
    if source == "det":
        n = (300, 300)
        src = [(rng.random(n[0]) < MU[0]).astype(float), np.full(n[1], MU[1])]
    else:  # the game, on the event G: last block of arm 1 all zero; arm 2 size unknown, set 0
        n = (10**9, 0)
        src = None
    pulls2 = []
    for t in range(1, T + 1):
        if t <= 2:
            a = t - 1
        else:
            s = t - 1  # index computed at the end of round s, used at round s+1
            idx = []
            for k in range(2):
                mhat = sums[k] / cnt[k]
                if alg == "UCB1":
                    idx.append(mhat + math.sqrt(2 * math.log(s) / cnt[k]))
                elif alg == "KL-UCB":
                    lev = math.log(s) + math.log(max(math.log(s), 1e-9))
                    idx.append(sup_level(lambda q: cnt[k] * kl(mhat, q), mhat, max(lev, 0)))
                elif alg == "BC-UCB":
                    ucb = mhat + math.sqrt(2 * math.log(s) / cnt[k])
                    m = math.ceil(math.log(s) / W**2)
                    if n[k] >= m:
                        if source == "det":
                            b = src[k][n[k] - m:].mean()
                        else:
                            b = 0.0  # on G
                        cap = b + L[k] + W
                    else:
                        cap = math.inf
                    idx.append(min(ucb, cap))
                elif alg == "KL-UCB-Tr":
                    lev = math.log(s) + math.log(max(math.log(s), 1e-9))
                    sm = src[k].mean()
                    f = lambda q: (cnt[k] * kinf(mhat, k == 0, q)
                                   + n[k] * kinf(sm, k == 0, q - L[k]))
                    idx.append(sup_level(f, mhat, max(lev, 0)))
            a = int(np.argmax(idx))  # ties: smallest index
        r = float(rng.random() < MU[0]) if a == 0 else MU[1]
        sums[a] += r
        cnt[a] += 1
        pulls2.append(cnt[1])
    return np.array(pulls2)[GRID - 1]


def main():
    rng = np.random.default_rng(20261210)
    cases = [("BC-UCB", "det"), ("UCB1", "det"), ("KL-UCB", "det"), ("KL-UCB-Tr", "det"),
             ("BC-UCB", "game")]
    out = {}
    for alg, src in cases:
        runs = np.array([run(alg, src, rng) for _ in range(RUNS)])
        out[(alg, src)] = runs
        print(f"{alg:10s} {src:5s} E N_2(T) = {runs[:, -1].mean():9.1f} "
              f"(sd {runs[:, -1].std():.1f})")
    np.savez(os.path.join(HERE, "results.npz"), grid=GRID, **{f"{a}_{s}": v for (a, s), v in out.items()})
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(figsize=(6, 3.6))
    styles = {("BC-UCB", "det"): ("C0", "-"), ("UCB1", "det"): ("C1", "--"),
              ("KL-UCB", "det"): ("C2", "-."), ("KL-UCB-Tr", "det"): ("C3", ":"),
              ("BC-UCB", "game"): ("C0", (0, (1, 1)))}
    labels = {("BC-UCB", "det"): "BC-UCB, deterministic sizes",
              ("UCB1", "det"): "UCB1 (source ignored)",
              ("KL-UCB", "det"): "KL-UCB (source ignored)",
              ("KL-UCB-Tr", "det"): "KL-UCB-Transfer, deterministic sizes",
              ("BC-UCB", "game"): "BC-UCB, prior game of Theorem 4.2(c)"}
    for key, runs in out.items():
        mean = runs.mean(0)
        se = runs.std(0) / math.sqrt(RUNS)
        c, ls = styles[key]
        ax.plot(GRID, mean, color=c, linestyle=ls, label=labels[key])
        ax.fill_between(GRID, mean - 2 * se, mean + 2 * se, color=c, alpha=0.2)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlabel("round t")
    ax.set_ylabel("mean number of pulls of arm 2")
    ax.legend(fontsize=7, loc="upper left")
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig_counts.pdf"))


if __name__ == "__main__":
    main()
