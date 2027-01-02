"""The profile c(T/K) of P020: proved bounds, and two policies on Bernoulli arms with one good arm.

    python3 profile_bounds.py run      # writes out_profile.csv (a few minutes)
    python3 profile_bounds.py plot     # fig_profile.pdf from out_profile.csv

Bounds: c(r) = sqrt r (1 - r/2) for r <= 1/2; then c(r) <= min((r - 1/8) / sqrt r, sqrt 2) (the second one is LS19,
Theorem 6), c(r) >= sqrt r (1 - r/2) for r <= 1, sqrt(r) c(r) is nondecreasing, and
c(r) >= sup over p0 < p1 of (p1 - p0)(1 - exp(-r kl)) / (sqrt r kl).
Simulation: K = 300 arms, one of mean p1 and the others of mean p0. For each ratio r = T/K and each policy we
keep the largest mean regret over a grid of pairs (p0, p1): a lower estimate of its worst case.
"""
import os
import sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
K, REPS = 300, 60
RATIOS = [0.25, 0.5, 1, 2, 4, 8, 16, 32, 64, 128, 256]


def kl(p, q):
    with np.errstate(divide="ignore", invalid="ignore"):
        a = np.where(p > 0, p * np.log(p / q), 0.0)
        b = np.where(p < 1, (1 - p) * np.log((1 - p) / (1 - q)), 0.0)
    return a + b


def lower(r):
    """Largest lower bound at the ratio r (grid over p0 < p1), and the pair that gives it."""
    g = np.r_[np.geomspace(1e-5, 0.02, 60), np.linspace(0.02, 0.98, 400), 1 - np.geomspace(0.02, 1e-5, 60)]
    p0, p1 = np.meshgrid(g, g, indexing="ij")
    ok = p1 > p0
    p0, p1 = p0[ok], p1[ok]
    d = kl(p0, p1)
    v = (p1 - p0) * -np.expm1(-r * d) / (np.sqrt(r) * d)
    i = v.argmax()
    w = np.sqrt(r) * (1 - r / 2) if r <= 1 else 0.0
    return max(v[i], w), p0[i], p1[i]


def grid(r):
    """Pairs (p0, p1): gaps x / (2 sqrt r) around 1/2, and around the best pair of the lower bound."""
    _, a, b = lower(r)
    out = [(a, b)]
    for x in (1.0, 1.5, 2.0, 2.5, 3.2, 4.0, 5.0):
        gap = min(x / (2 * np.sqrt(r)), 0.98)
        for c in (0.5, (a + b) / 2):
            lo = np.clip(c - gap / 2, 0.01, 0.99 - gap)
            out.append((lo, lo + gap))
    return np.array(sorted(set((round(u, 5), round(v, 5)) for u, v in out)))


def simulate(name, r, rng):
    T, pairs = int(round(r * K)), grid(r)
    R = len(pairs) * REPS
    mu = np.repeat(pairs, REPS, axis=0)
    p = np.repeat(mu[:, :1], K, axis=1)
    p[np.arange(R), rng.integers(K, size=R)] = mu[:, 1]
    N, S, I = np.zeros((R, K)), np.zeros((R, K)), np.full((R, K), np.inf)
    order = np.arange(R)
    for t in range(T):
        a = np.full(R, t) if t < K else I.argmax(1)
        S[order, a] += rng.random(R) < p[order, a]
        N[order, a] += 1
        n, m = N[order, a], S[order, a] / N[order, a]
        y = T / (K * n)
        l = np.log(np.maximum(y, 1.0))
        if name == "moss":
            I[order, a] = m + np.sqrt(l / n)
        else:                                   # KL-UCB++: largest q with n kl(m, q) <= log_+(y (1 + log_+^2 y))
            lev = np.log(np.maximum(y * (1 + l * l), 1.0)) / n
            lo, hi = m.copy(), np.ones(R)
            for _ in range(18):
                q = (lo + hi) / 2
                ok = kl(m, np.minimum(q, 1 - 1e-12)) <= lev
                lo, hi = np.where(ok, q, lo), np.where(ok, hi, q)
            I[order, a] = lo
    reg = ((p.max(1)[:, None] - p) * N).sum(1) / np.sqrt(K * T)
    reg = reg.reshape(len(pairs), REPS)
    i = reg.mean(1).argmax()
    return reg[i].mean(), 1.96 * reg[i].std(ddof=1) / np.sqrt(REPS), pairs[i]


def run():
    rng = np.random.default_rng(20)
    with open(os.path.join(HERE, "out_profile.csv"), "w") as f:
        f.write("policy,ratio,regret,halfwidth,p0,p1\n")
        for name in ("moss", "klucbpp"):
            for r in RATIOS:
                m, e, (a, b) = simulate(name, r, rng)
                print(name, r, round(m, 3), round(e, 3), a, b, "lower %.3f" % lower(r)[0], flush=True)
                f.write(f"{name},{r},{m:.4f},{e:.4f},{a},{b}\n")


def plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})
    x = np.geomspace(0.05, 1000, 160)
    lo = np.array([lower(r)[0] for r in x])
    lo = np.maximum.accumulate(lo * np.sqrt(x)) / np.sqrt(x)     # sqrt(r) c(r) is nondecreasing
    up = np.where(x <= .5, np.sqrt(x) * (1 - x / 2), np.minimum((x - .125) / np.sqrt(x), np.sqrt(2)))
    fig, ax = plt.subplots(figsize=(6.2, 3.3))
    ax.fill_between(x, lo, up, color="#8a8a86", alpha=.16, lw=0, label=r"possible values of $\mathfrak{c}(T/K)$")
    ax.plot(x, up, color="#52514e", lw=1.2, ls="--", label="upper bound")
    ax.plot(x, lo, color="#52514e", lw=1.6, label="lower bound")
    ax.plot([450, 1000], [.4548] * 2, color="#2a78d6", lw=1.6)
    ax.plot([450, 1000], [.5285] * 2, color="#2a78d6", lw=1.6, label=r"bounds on the limit $\mathfrak{c}(\infty)$")
    rows = [l.split(",") for l in open(os.path.join(HERE, "out_profile.csv")).read().split("\n")[1:] if l]
    for name, lab, col, mk in (("moss", "MOSS", "#eb6834", "s"), ("klucbpp", "KL-UCB++", "#1baf7a", "^")):
        d = np.array([[float(v) for v in q[1:4]] for q in rows if q[0] == name])
        ax.errorbar(d[:, 0], d[:, 1], yerr=d[:, 2], color=col, marker=mk, ms=4.5, lw=1.3, capsize=2, label=lab + ", $K=300$")
    ax.set_xscale("log")
    ax.set_ylim(0, 1.5)
    ax.set_xlim(.05, 1000)
    ax.set_xlabel("$T/K$")
    ax.set_ylabel(r"regret / $\sqrt{KT}$")
    ax.grid(alpha=.25, lw=.5)
    ax.spines[["top", "right"]].set_visible(False)
    fig.legend(frameon=False, fontsize=8, ncol=3, loc="lower center")
    fig.tight_layout(rect=(0, .12, 1, 1))
    fig.savefig(os.path.join(HERE, "fig_profile.pdf"))


if __name__ == "__main__":
    run() if sys.argv[1] == "run" else plot()
