"""Experiments of P020: regret / sqrt(KT) against the height M of the good arms.

    python3 experiments.py run POLICY SEED     # POLICY in stc, moss, klucbpp, ts; writes out_POLICY_SEED.csv
    python3 experiments.py plot                # fig_regret.pdf from the csv files

Unit-variance Gaussian rewards, K arms, T = K n. Drift g means a mean reward g / sqrt(n).
Family 1: one arm of drift M, the others 0.  Family 2: six arms of drift M, one of drift M + 2.3.
"""
import glob
import os
import sys
import numpy as np

K, n = 300, 400
T = K * n
MS = np.array([0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.5, 8.0])
HERE = os.path.dirname(os.path.abspath(__file__))
REPS = {"stc": 150, "moss": 100, "klucbpp": 100, "ts": 8}


def instances(reps):
    g = np.zeros((2, len(MS), reps, K))
    g[0, :, :, 0] = MS[:, None]
    g[1, :, :, :6] = MS[:, None, None]
    g[1, :, :, 6] = MS[:, None] + 2.3
    return g.reshape(-1, K)


def index_policy(name, g, rng):
    """MOSS, KL-UCB++ (Gaussian) and Thompson sampling (flat prior), all runs in parallel."""
    R = len(g)
    mu = g / np.sqrt(n)
    N = np.ones((R, K))
    S = mu + rng.standard_normal((R, K))
    rows = np.arange(R)

    def bonus(N):
        y = T / (K * N)
        l = np.log(np.maximum(y, 1.0))
        if name == "moss":                         # Audibert-Bubeck, scaled to unit variance
            return np.sqrt(4 * l / N)
        return np.sqrt(2 * np.log(np.maximum(y * (1 + l * l), 1.0)) / N)   # Menard-Garivier

    if name != "ts":
        I = S / N + bonus(N)
    mean, sd = S / N, 1 / np.sqrt(N)
    for _ in range(T - K):
        if name == "ts":
            a = np.argmax(mean + sd * rng.standard_normal((R, K), dtype=np.float32), axis=1)
        else:
            a = np.argmax(I, axis=1)
        N[rows, a] += 1
        S[rows, a] += mu[rows, a] + rng.standard_normal(R)
        if name == "ts":
            mean[rows, a] = S[rows, a] / N[rows, a]
            sd[rows, a] = 1 / np.sqrt(N[rows, a])
        else:
            I[rows, a] = S[rows, a] / N[rows, a] + bonus(N[rows, a])
    return ((g.max(1)[:, None] - g) * N).sum(1) / np.sqrt(n) / np.sqrt(K * T)


def stc_policy(g, rng, J=60, tau=8.0, conf=16.0):
    """Finite version of STC. Same slopes, clock and thresholds as the main schedule, with J phases.
    Differences with Algorithm 1, which needs more pulls per arm than any real horizon: the level z
    is the pooled mean of the arms not found so far, the initial best level is 0, the overshoot of a
    test is carried over to the next phases, in units of time, and a test stops at own time min(tau, conf / slope^2).
    The commitment is to the set of the arms found, on which MOSS is run until the end."""
    out = np.zeros(len(g))
    x = np.arange(1, J + 1) / J
    al = np.maximum(0.84, 0.56 / x)
    c = 0.69 * x**3
    u = np.diff(np.r_[0, c])
    b = 0.65 / x**3 - 0.27
    b[-1] = 0
    for r, d in enumerate(g):
        X, Np = np.zeros(K), np.zeros(K)           # cumulative scaled rewards, pulls
        credit, found = np.zeros(K), np.zeros(K, bool)
        B, best, used = 0.0, -1, 0
        for j in range(J):
            ok = ~found
            z = X[ok].sum() / (Np[ok].sum() / n) if Np[ok].sum() else 0.0
            act = np.flatnonzero(u[j] - credit > 0)
            Y = al[j] * credit                     # the test stops when Y >= alpha u
            own = np.zeros(K)
            idle = np.setdiff1d(np.arange(K), act)
            credit[idle] -= u[j]
            cap = int(min(tau, conf / al[j] ** 2) * n) + 1
            while len(act):                        # blocks of pulls, cut at the first crossing
                m = min(cap - int(own[act[0]]), 16 if len(act) > 40 else 200)
                inc = d[act][:, None] / n + rng.standard_normal((len(act), m)) / np.sqrt(n)
                path = Y[act][:, None] - np.cumsum(inc - (z + al[j]) / n, axis=1)
                hit = path >= al[j] * u[j]
                done = hit.any(1)
                last = np.where(done, hit.argmax(1), m - 1)
                rows = np.arange(len(act))
                X[act] += np.cumsum(inc, axis=1)[rows, last]
                Np[act] += last + 1
                used += int((last + 1).sum())
                own[act] += last + 1
                Y[act] = path[rows, last]
                credit[act[done]] = Y[act[done]] / al[j] - u[j]
                long = own[act] >= cap
                for k in act[long & ~done]:
                    found[k], credit[k] = True, 0.0
                    if X[k] / (Np[k] / n) - z > B:
                        B, best = X[k] / (Np[k] / n) - z, k
                act = act[~done & ~long]
            if B >= b[j] or used >= T:
                break
        if best < 0:
            best = int(np.argmax(X / np.maximum(Np, 1) - 1e9 * (Np < 0.1 * Np.max())))
            found[best] = True
        # commit: MOSS on the arms found, in blocks of 20 pulls
        k = np.flatnonzero(found)
        left, block = T - used, 20
        if len(k) == 1:
            Np[k] += max(left, 0)
        else:
            s, N = X[k] * np.sqrt(n), Np[k].copy()
            mu = d[k] / np.sqrt(n)
            for w in rng.standard_normal(max(left, 0) // block):
                l = np.log(np.maximum(left / (len(k) * N), 1.0))
                a = int(np.argmax(s / N + np.sqrt(4 * l / N)))
                s[a] += block * mu[a] + np.sqrt(block) * w
                N[a] += block
            Np[k] = N
        out[r] = ((d.max() - d) * Np).sum() / np.sqrt(n) / np.sqrt(K * T)
    return out


def run(name, seed):
    rng = np.random.default_rng([seed, len(name)])
    g = instances(REPS[name])
    v = stc_policy(g, rng) if name == "stc" else index_policy(name, g, rng)
    v = v.reshape(2, len(MS), REPS[name])
    with open(os.path.join(HERE, f"out_{name}_{seed}.csv"), "w") as f:
        f.write("family,M,runs,sum,sum_of_squares\n")
        for a in range(2):
            for i, M in enumerate(MS):
                f.write(f"{a + 1},{M},{REPS[name]},{v[a, i].sum():.5f},{(v[a, i] ** 2).sum():.5f}\n")
    for a in range(2):
        print(name, "family", a + 1, np.round(v[a].mean(1), 3), "+-", np.round(1.96 * v[a].std(1) / np.sqrt(REPS[name]), 3))


def plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})
    style = {"stc": ("STC (finite version)", "#2a78d6", "o", "-"), "moss": ("MOSS", "#eb6834", "s", "--"),
             "klucbpp": ("KL-UCB++", "#1baf7a", "^", "-."), "ts": ("Thompson sampling", "#4a3aa7", "D", ":")}
    fig, ax = plt.subplots(1, 2, figsize=(7.2, 3.2), sharey=True)
    for name, (lab, col, mk, ls) in style.items():
        d = np.vstack([np.loadtxt(f, delimiter=",", skiprows=1)
                       for f in sorted(glob.glob(os.path.join(HERE, f"out_{name}_*.csv")))])
        for a in range(2):
            m, e = [], []
            for M in MS:
                c, s1, s2 = d[(d[:, 0] == a + 1) & (d[:, 1] == M), 2:].sum(0)
                m.append(s1 / c)
                e.append(1.96 * np.sqrt((s2 / c - (s1 / c) ** 2) / (c - 1)))
            m, e = np.array(m), np.array(e)
            print(name, a + 1, int(c), "max %.3f" % m.max(), np.round(m, 3), np.round(e, 3))
            ax[a].plot(MS, m, ls, color=col, marker=mk, ms=3.5, lw=1.6, label=lab)
            ax[a].fill_between(MS, m - e, m + e, color=col, alpha=.18, lw=0)
    from limit_process import limit_risk
    for a in range(2):
        lim = [limit_risk(M, 6 * a, M + 2.3 * a, 400) for M in MS]
        ax[a].plot(MS, lim, color=style["stc"][1], lw=1, alpha=.6, label="STC, limit of many arms")
    for a, t in enumerate(["one good arm of height $M$", "six good arms of height $M$, one of height $M+2.3$"]):
        ax[a].set_title(t, fontsize=9)
        ax[a].set_xlabel("height $M$")
        ax[a].grid(alpha=.25, lw=.5)
        ax[a].spines[["top", "right"]].set_visible(False)
        ax[a].axhline(1.057, color="#555555", lw=.9, label="bound 1.057 (limit)")
        ax[a].set_ylim(0)
    ax[0].set_ylabel(r"regret / $\sqrt{KT}$")
    h, l = ax[0].get_legend_handles_labels()
    fig.legend(h, l, frameon=False, fontsize=8, ncol=3, loc="lower center")
    fig.tight_layout(rect=(0, .13, 1, 1))
    fig.savefig(os.path.join(HERE, "fig_regret.pdf"))


if __name__ == "__main__":
    if sys.argv[1] == "run":
        run(sys.argv[2], int(sys.argv[3]))
    else:
        plot()
