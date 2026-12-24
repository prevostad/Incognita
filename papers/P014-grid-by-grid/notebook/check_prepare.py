"""The learner Prepare (Definition def:prepare), two Bernoulli arms: figure of the plans, sanity checks.

    python3 check_prepare.py      # a few seconds; writes results/plans.csv, fig3_plans.pdf, results/prepare.txt

Batch by batch: in each batch the played arm comes first, the other arm is brought to its request in the
last rounds, so the counts have a closed form given the statistics at the start of the batch.
  plans.csv, fig3_plans.pdf: the figure of the paper, mean counts of three plans on a grid whose ratios grow;
  prepare.txt: not used in the paper. It checks the definition (requests fit, invariants of Lemma
  lem:prep-service) and gives medians on a grid with growing ratios and on the grid of Corollary cor:logbatch.
Batch ends are Python integers; rewards of batches above 10^15 rounds use a normal approximation,
and above 10^300 rounds their mean.
"""
import csv
import math
import os

import numpy as np

P = (0.8, 0.4)
RUNS = 400
KA = 0.4 * math.log(0.4 / 0.8) + 0.6 * math.log(0.6 / 0.2)


def kl(p, q):
    if q >= 1.0:
        return math.inf
    if p >= q:
        return 0.0
    out = (1 - p) * math.log((1 - p) / (1 - q))
    return out + (p * math.log(p / q) if p > 0 else 0.0)


def successes(rng, n, p):
    if n <= 0:
        return 0
    if n < 10 ** 15:
        return int(rng.binomial(n, p))
    mean = n * round(10 * p) // 10
    return mean if n > 10 ** 300 else mean + int(math.sqrt(n * p * (1 - p)) * rng.standard_normal())


def prepare(grid, psi, gamma, rng, inside=None):
    """grid[l], psi[l], gamma[l] for l = 1..; returns the counts of arm 1 at the ends (and inside a batch)."""
    L = len(grid) - 3
    logt = [0.0] + [math.log(t) for t in grid[1:]]
    B = [0] + [grid[l] - grid[l - 1] for l in range(1, len(grid))]
    V, Vm = [0, 1], [0, 1]
    for l in range(2, L + 2):
        V.append(max(1, min(math.ceil(gamma[l] * psi[l]), B[l] // 4)))
        Vm.append(min(V[l], math.ceil(gamma[l] * logt[l + 1])))
    N = [(grid[1] + 1) // 2, grid[1] // 2]
    S = [successes(rng, N[c], P[c]) for c in (0, 1)]
    counts, mids, prev_hurried = [N[1]], [], False
    for l in range(1, L + 1):
        mean = [S[c] / N[c] for c in (0, 1)]
        cand = [c for c in (0, 1) if N[c] >= V[l]]
        assert cand                                   # the reference exists
        ref = max(cand, key=lambda c: (mean[c], -c))
        play = ref if (l == 1 or not prev_hurried) else max((0, 1), key=lambda c: (mean[c], -c))
        o = 1 - play
        hurried = psi[l] < logt[l + 2] - 1e-12
        q = kl(mean[o], mean[ref])
        if o != ref and N[o] * q >= psi[l]:
            z = min(V[l + 1], math.ceil((1 + psi[l] ** (-1 / 3)) * psi[l + 1] / q))
            if hurried:
                z = max(z, Vm[l + 1])
        else:
            z = V[l + 1]
        d = max(z - N[o], 0)
        assert d <= B[l + 1]
        if inside is not None and l + 1 in inside:    # count of arm 1 at an end skipped by the sub-grid
            left = grid[l + 1] - inside[l + 1]
            mids.append(N[1] + max(0, d - left) if o == 1 else N[1] + B[l + 1] - d)
        S[o] += successes(rng, d, P[o])
        S[play] += successes(rng, B[l + 1] - d, P[play])
        N[o] += d
        N[play] += B[l + 1] - d
        assert N[play] >= V[l + 1]
        prev_hurried = hurried
        counts.append(N[1])
    return counts, mids


def mean_counts(grid, psi, gamma, inside=None):
    rng = np.random.default_rng(20261224)
    runs = [prepare(grid, psi, gamma, rng, inside) for _ in range(RUNS)]
    return [np.median([float(r[k][i]) for r in runs]) for k in (0, 1) for i in range(len(runs[0][k]))], len(runs[0][0])


# ------------------------------------------------------------------ the figure of the paper
RUNS_FIG, FIRST_END, ENDS_FIG, LAST_RANK = 2000, 64, 10, 8
HERE = os.path.dirname(os.path.abspath(__file__))
PLANS = ["pay now", "always hurried", "hurried at even ranks"]


def growing_grid(first, ends):
    """t_1 = first and t_{l+1} = floor(t_l^(l/2+1)): the ratios tend to infinity."""
    grid = [0, first]
    for l in range(1, ends):
        t = grid[-1]
        grid.append(t ** (l // 2 + 1) if l % 2 == 0 else math.isqrt(t ** (l + 2)))
    return grid


def run_plans():
    grid = growing_grid(FIRST_END, ENDS_FIG)
    lt = [0.0] + [math.log(t) for t in grid[1:]]
    n = len(grid)
    # beyond the last known end psi is cut, which no count at a rank up to LAST_RANK uses
    two = [0] + [lt[min(l + 2, n - 1)] for l in range(1, n)]
    one = [0] + [lt[min(l + 1, n - 1)] for l in range(1, n)]
    psis = [two, one, [0] + [two[l] if l % 2 else one[l] for l in range(1, n)]]
    gamma = [1.0, 1.0, 1.0] + [min(1 + lt[l - 2], 1 + math.log(l)) for l in range(3, n)]
    with open(os.path.join(HERE, "results", "plans.csv"), "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["plan", "ell", "log10_t_ell", "mean", "se", "log_t_ell+1", "log_t_ell+2", "K_a"])
        for name, psi in zip(PLANS, psis):
            rng = np.random.default_rng(20261224)
            runs = [prepare(grid, psi, gamma, rng)[0] for _ in range(RUNS_FIG)]
            for l in range(2, LAST_RANK + 1):
                c = np.array([float(r[l - 1]) for r in runs])
                w.writerow([name, l, round(lt[l] / math.log(10), 2), round(c.mean(), 3),
                            round(c.std(ddof=1) / math.sqrt(RUNS_FIG), 3), round(lt[l + 1], 4),
                            round(lt[l + 2], 4), round(KA, 6)])


def figure():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False})
    with open(os.path.join(HERE, "results", "plans.csv")) as f:
        rows = list(csv.DictReader(f))
    fig, ax = plt.subplots(figsize=(5.6, 3.2))
    for name, col, mark, ls in zip(PLANS, ["#257de0", "#f47230", "#00b894"], "os^", ["-", "-", ":"]):
        q = [r for r in rows if r["plan"] == name]
        ell = [int(r["ell"]) for r in q]
        scale = np.array([float(r["K_a"]) / float(r["log_t_ell+2"]) for r in q])
        y, s = np.array([float(r["mean"]) for r in q]), 1.96 * np.array([float(r["se"]) for r in q])
        ax.plot(ell, scale * y, marker=mark, ls=ls, ms=5, lw=1.6, color=col, label=name)
        ax.fill_between(ell, scale * (y - s), scale * (y + s), color=col, alpha=0.2, lw=0)
    ax.axhline(1, color="k", ls="--", lw=1, label="two ends ahead")
    ax.plot(ell, [float(r["log_t_ell+1"]) / float(r["log_t_ell+2"]) for r in q], color="0.45", ls="-.", lw=1,
            label="one end ahead")
    ax.set_xlabel("batch $\\ell$")
    ax.set_ylabel(r"count $\times\ \mathcal{K}_{\inf}/\log t_{\ell+2}$")
    ax.set_ylim(0, 1.2)
    ax.legend(fontsize=7.5, frameon=False, loc="center left", bbox_to_anchor=(1.0, 0.5))
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig3_plans.pdf"))


def main():
    run_plans()
    figure()
    out = []
    # 1. growing ratios: t_{l+1} = t_l^(l/2+1)
    grid = [0, 16]
    for l in range(1, 10):
        t = grid[-1]
        grid.append(t ** (l // 2 + 1) if l % 2 == 0 else math.isqrt(t ** (l + 2)))
    lt = [0.0] + [math.log(t) for t in grid[1:]] + [0.0]
    n = len(grid)
    gamma = [1.0, 1.0, 1.0] + [min(1 + lt[l - 2], 1 + math.log(l)) for l in range(3, n)]
    plans = {
        "pay now (psi = log t_{l+2})": [0] + [lt[min(l + 2, n - 1)] for l in range(1, n)],
        "always hurried (psi = log t_{l+1})": [0] + [lt[min(l + 1, n - 1)] for l in range(1, n)],
        "alternating (hurried at even l)": [0] + [lt[min(l + (2 if l % 2 else 1), n - 1)] for l in range(1, n)],
    }
    out.append("grid t_{l+1} = t_l^(l/2+1), t_1 = 16; medians over %d runs; K_a = %.4f" % (RUNS, KA))
    for name, psi in plans.items():
        c, m = mean_counts(grid, psi, gamma)
        out.append(name)
        for l in range(3, m):
            out.append("  l=%2d  K_a N/log t_{l+1} = %7.2f   K_a N/log t_{l+2} = %6.2f" %
                       (l, KA * c[l - 1] / lt[l + 1], KA * c[l - 1] / lt[l + 2]))
    # 2. the grid of Corollary cor:logbatch, the sub-grid skipping u_n
    x, cc = 1.5, 1.0
    ends, us = [8], {}
    for b in range(1, 8):
        u = ends[-1]
        v = u + math.ceil(cc * math.log(u))
        w = math.ceil(v ** x) if v < 10 ** 15 else math.isqrt(v ** 3)
        z = math.ceil(w ** x) if w < 10 ** 15 else math.isqrt(w ** 3)
        if b > 1:
            ends[-1] = v                              # u_n is replaced by v_n in the sub-grid
            us[len(ends)] = u
        else:
            ends.append(v)
        ends += [w, z] + [z * 2 ** i for i in range(1, b + 1)]
    grid = [0] + ends
    n = len(grid)
    lt = [0.0] + [math.log(t) for t in grid[1:]]
    psi = [0] + [lt[min(l + 2, n - 1)] for l in range(1, n)]
    gamma = [1.0, 1.0, 1.0] + [min(1 + lt[l - 2], 3.0) for l in range(3, n)]
    ins = {l: u for l, u in us.items() if l <= n - 3}
    c, m = mean_counts(grid, psi, gamma, ins)
    out.append("grid of cor:logbatch, x = %.1f, c = %.1f: predicted K_a N(u_n)/log u_n -> %.3f, K_a N(v_n)/log v_n -> %.3f" %
               (x, cc, max(x, x * x - cc * KA), x * x))
    for (l, u), mid in zip(sorted(ins.items()), c[m:]):
        out.append("  u_n = %.2e: K_a N(u_n)/log u_n = %.2f, at v_n %.2f" % (u, KA * mid / math.log(u), KA * c[l - 1] / lt[l]))
    text = "\n".join(out) + "\n"
    print(text)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "prepare.txt"), "w") as f:
        f.write(text)


if __name__ == "__main__":
    main()
