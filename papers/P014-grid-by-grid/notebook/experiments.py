"""Numerical experiments of P014 (Section "Numerical experiments").

    python3 experiments.py            # runs both experiments, writes results/ and the two figures
    python3 experiments.py --figures  # redraws the figures from results/

The baselines (HY, IMED and kl-UCB with frozen statistics, batched Thompson sampling) and the
divergence K_inf are those of papers/P000-hy-unknown-imposed-grid/notebook/experiments.py, imported.
TwoAhead is implemented exactly as in Definition def:algo (levels, fitted nets, margins h^(-1/3)).
"""
import argparse
import csv
import importlib.util
import math
import multiprocessing
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
P000 = os.path.join(HERE, "..", "..", "P000-hy-unknown-imposed-grid", "notebook", "experiments.py")
_spec = importlib.util.spec_from_file_location("p000_experiments", P000)
ex = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ex)

SEED = 20261224


# ------------------------------------------------------------------ the levels of the three models
def level_fun(model, grid, X):
    """lambda_t for a round t of batch j (j = 1, 2, ...; grid[j-1] is the end of batch j)."""
    if model == 0:                       # knows nothing ahead: X^2 log t
        return lambda t, j: max(1.0, X * X * math.log(t))
    if model == 2:                       # knows the end of the next batch: X log t_{j+1}
        return lambda t, j: X * math.log(grid[j])
    return lambda t, j: math.log(grid[j + 1])          # three ends ahead: log t_{j+2}


def fitted_net(h, B, K):
    return max(1, min(math.ceil(h * h), B // (2 * K)))


def blind_net(h):
    return math.ceil(h * h)


class TwoAhead:
    """TwoAhead(lambda, U), K arms; interface of the P000 script."""

    def __init__(self, K, atoms, grid, model, X):
        self.K, self.atoms, self.grid, self.model = K, atoms, grid, model
        self.lev = level_fun(model, grid, X)
        self.ell, self.U = 0, 1
        self.cols = np.arange(K)[None, :]

    def end_batch(self, ell, ends, N, C):
        t, rows = ends[-1], np.arange(N.shape[0])
        if self.model == 0 and ell > 1 and t < self.kept + 2 * self.K * self.U:
            return                       # an end that the thinned grid skips (Definition def:thinned)
        self.kept = t
        mean = (C @ self.atoms) / N
        cand = N >= self.U
        none = ~cand.any(axis=1)
        cand[none] = True
        self.leader = np.argmax(np.where(cand, mean, -np.inf), axis=1)
        ref = mean[rows, self.leader]
        self.Kh = ex.kinf(C.astype(float), ref[:, None], self.atoms)
        self.Kh = np.where(ref[:, None] >= 1.0, np.inf, self.Kh)    # K_inf(., 1) = +inf (def:kinf)
        h = self.lev(t, ell)
        with np.errstate(invalid="ignore"):
            self.rejected = N * self.Kh >= h
        self.omega = h ** (-1.0 / 3.0)
        self.notleader = self.cols != self.leader[:, None]
        B = self.grid[ell] - self.grid[ell - 1]
        self.U = blind_net(h) if self.model == 0 else fitted_net(h, B, self.K)
        self.ell = ell

    def targets(self, t):
        lam = self.lev(t, self.ell + 1)
        with np.errstate(divide="ignore", invalid="ignore"):
            plan = np.ceil((1 + self.omega) * lam / self.Kh) + 2
        plan = np.where(self.rejected, np.minimum(self.U, plan), self.U)
        return np.where(self.notleader, plan, 0)

    def act(self, t, N):
        if self.ell == 0:
            return np.full(N.shape[0], (t - 1) % self.K)
        need = N < self.targets(t)
        return np.where(need.any(axis=1), np.argmax(need, axis=1), self.leader)


# ------------------------------------------------------------------ experiment 1: regret, round by round
GRID1 = [8, 16, 32, 64, 128, 256, 6400, 12800, 25600, 51200, 102400, 204800, 409600]
T1, R1 = 100_000, 200
T_LONG = 6400                            # the end of the long batch of GRID1
MEANS1 = [0.7, 0.5, 0.4]


def simulate(make, seed):
    atoms, probs = ex.bernoulli(MEANS1)
    means = np.array(MEANS1)
    rng = np.random.default_rng(seed)
    K = len(means)
    perm = np.argsort(rng.random((R1, K)), axis=1)
    pr, gap = probs[perm], (means.max() - means)[perm]
    alg = make(K, atoms, rng)
    N = np.zeros((R1, K), dtype=np.int64)
    Nobs, C = N.copy(), np.zeros((R1, K, 2), dtype=np.int64)
    pts = sorted(set(np.unique(np.round(np.logspace(0, 5, 160)).astype(int))) | {t for t in GRID1 if t <= T1})
    pset, ends, seen, rec, rows = set(pts), set(GRID1), [], [], np.arange(R1)
    wrong = None                         # (runs with a sub-optimal leader until T_LONG, their share of the regret)
    for t in range(1, T1 + 1):
        N[rows, alg.act(t, N)] += 1
        if t in pset:
            rec.append((N * gap).sum(axis=1))
        if t == T_LONG and isinstance(alg, TwoAhead):    # alg.leader is still the leader used up to T_LONG
            bad, reg = gap[rows, alg.leader] > 0, (N * gap).sum(axis=1)
            wrong = (alg.kept, int(bad.sum()), float(reg[bad].sum() / reg.sum()))
        if t in ends:
            C += rng.multinomial(N - Nobs, pr)
            Nobs = N.copy()
            seen.append(t)
            alg.end_batch(len(seen), list(seen), N.copy(), C.copy())
    return np.array(pts), np.array(rec), wrong


ALGS1 = {
    "TwoAhead, three ends known": lambda K, a, r: TwoAhead(K, a, GRID1, 3, None),
    "TwoAhead, no end known ($X=2$)": lambda K, a, r: TwoAhead(K, a, GRID1, 0, 2.0),
    "HY": lambda K, a, r: ex.HY(K, a, r, GRID1),
    "IMED (frozen)": lambda K, a, r: ex.IMEDFrozen(K, a, r, GRID1),
    "KL-UCB (frozen)": lambda K, a, r: ex.KLUCBFrozen(K, a, r, GRID1),
    "Thompson (batched)": lambda K, a, r: ex.BatchedTS(K, a, r, GRID1),
}


def one1(name):
    return simulate(ALGS1[name], SEED)


def run1():
    # one process per algorithm, one core left free; the seeds do not depend on the split
    with multiprocessing.Pool(max(1, min(len(ALGS1), (os.cpu_count() or 2) - 1))) as pool:
        results = pool.map(one1, list(ALGS1), chunksize=1)
    with open(os.path.join(RES, "regret.csv"), "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["algorithm", "t", "mean", "se", "median"])
        for name, (pts, rec, _) in zip(ALGS1, results):
            for t, r in zip(pts, rec):
                w.writerow([name, t, round(r.mean(), 3), round(r.std(ddof=1) / math.sqrt(R1), 3),
                            round(float(np.median(r)), 3)])
            print(name, "regret at T:", rec[-1].mean().round(1), "median", np.median(rec[-1]).round(1),
                  "max", rec[-1].max().round(1), flush=True)
    with open(os.path.join(RES, "wrong_leader.txt"), "w") as f:
        f.write("Runs of TwoAhead (out of %d) whose leader is sub-optimal until t = %d\n" % (R1, T_LONG))
        for name, (_, _, wrong) in zip(ALGS1, results):
            if wrong is not None:
                f.write("%s: leader chosen at t = %d; sub-optimal in %d runs, which make %.1f%% of the regret at %d\n"
                        % (name, wrong[0], wrong[1], 100 * wrong[2], T_LONG))


# ------------------------------------------------------------------ experiment 2: counts, batch by batch
X2, R2 = 1.5, 2000
MEANS2 = [0.8, 0.4]


def grid2():
    """Blocks of four doublings, then two long batches of ratio X2; ends below 10^18, then doublings."""
    g = [64]
    while True:
        for _ in range(4):
            g.append(2 * g[-1])
        for _ in range(2):
            g.append(math.ceil(g[-1] ** X2))
        if g[-1] > 1e18:
            break
    keep = [t for t in g if t < 4e18]
    return g, len(keep)


def run2():
    atoms, probs = ex.bernoulli(MEANS2)
    p = np.array(MEANS2)
    grid, n = grid2()
    Ka = float(ex.kl_bern(np.array(p[1]), np.array(p[0])))
    out = []
    for name in ["three ends known", "two ends known", "no end known", "IMED (frozen)"]:
        model = {"three ends known": 3, "two ends known": 2, "no end known": 0}.get(name)
        rng = np.random.default_rng(SEED + 1)
        N = np.zeros((R2, 2), dtype=np.int64)
        N[:, 0], N[:, 1] = (grid[0] + 1) // 2, grid[0] // 2
        S = np.stack([rng.binomial(N[:, i], p[i]) for i in range(2)], axis=1)
        alg = TwoAhead(2, atoms, grid, model, X2) if model is not None else ex.IMEDFrozen(2, atoms, rng, grid)
        rows = np.arange(R2)
        for ell in range(1, n + 1):
            t = grid[ell - 1]
            out.append([name, ell, t, N[:, 1].mean(), N[:, 1].std(ddof=1) / math.sqrt(R2),
                        float(np.median(N[:, 1])), int((N[:, 1] > t / 4).sum())])
            if ell == n:
                break
            C = np.stack([N - S, S], axis=2)
            alg.end_batch(ell, grid[:ell], N.copy(), C)
            total = grid[ell]
            if model is not None:
                tgt = np.maximum(N, alg.targets(total)).astype(np.int64)
                lead = alg.leader
                other = 1 - lead
                new = N.copy()
                # the batch may be too short for the target of the other arm (never here after batch 1)
                new[rows, other] = np.minimum(tgt[rows, other], N[rows, other] + total - t)
            else:       # frozen IMED: the non-leader is pulled while N K + log N < log N_leader
                m = S / N
                lead = np.argmax(m, axis=1)
                other = 1 - lead
                Kd, new = alg.Kd[rows, other], N.copy()
                lo, hi = N[rows, other].astype(float), np.full(R2, float(total))
                for _ in range(80):
                    mid = 0.5 * (lo + hi)
                    with np.errstate(divide="ignore", invalid="ignore"):
                        low = mid * Kd + np.log(mid) < np.log(np.maximum(total - mid, 1.0))
                    lo, hi = np.where(low, mid, lo), np.where(low, hi, mid)
                new[rows, other] = np.maximum(N[rows, other], np.ceil(lo).astype(np.int64))
            new[rows, lead] = total - new[rows, other]
            S += np.stack([rng.binomial(new[:, i] - N[:, i], p[i]) for i in range(2)], axis=1)
            N = new
        print(name, "done", flush=True)
    with open(os.path.join(RES, "counts.csv"), "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["learner", "ell", "t", "mean", "se", "median", "runs_with_a_above_t/4", "K_a", "log_t_ell+2"])
        for r in out:
            w.writerow(r[:3] + [round(r[3], 3), round(r[4], 3), r[5], r[6], round(Ka, 6),
                                round(math.log(grid[r[1] + 1]), 4)])


# ------------------------------------------------------------------ figures
def read(name):
    with open(os.path.join(RES, name)) as f:
        return list(csv.DictReader(f))


COL = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17"]
STY = ["-", "-", "--", "-.", ":", (0, (5, 1, 1, 1))]


def figures():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False})
    rows = read("regret.csv")
    fig, axes = plt.subplots(1, 2, figsize=(7.4, 3.3), sharex=True)
    for ax, key in zip(axes, ["mean", "median"]):
        for c, ls, name in zip(COL, STY, ALGS1):
            r = [q for q in rows if q["algorithm"] == name and int(q["t"]) >= 8]
            t, y = [int(q["t"]) for q in r], np.array([float(q[key]) for q in r])
            ax.plot(t, np.maximum(y, 0.5), color=c, ls=ls, lw=1.6, label=name)
            if key == "mean":
                s = np.array([float(q["se"]) for q in r])
                ax.fill_between(t, np.maximum(y - 1.96 * s, 0.5), y + 1.96 * s, color=c, alpha=0.15, lw=0)
        for e in GRID1:
            if e <= T1:
                ax.axvline(e, color="0.85", lw=0.6, zorder=0)
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlabel("round $t$")
        ax.set_title(key + " regret")
    axes[0].set_ylabel("regret $R(t)$")
    axes[0].legend(fontsize=6.8, frameon=False)
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig1_regret.pdf"))
    rows = read("counts.csv")
    fig, axes = plt.subplots(1, 2, figsize=(7.4, 3.3))
    names = ["three ends known", "two ends known", "no end known", "IMED (frozen)"]
    for c, name in zip([COL[0], COL[2], COL[1], COL[3]], names):
        r = [q for q in rows if q["learner"] == name and int(q["ell"]) >= 2]
        ell = [int(q["ell"]) for q in r]
        L2, Ka = np.array([float(q["log_t_ell+2"]) for q in r]), float(r[0]["K_a"])
        key = "mean"
        y = np.array([float(q[key]) for q in r])
        lab = name
        axes[0].plot(ell, y, "o-", ms=2.5, lw=1.2, color=c, label=lab)
        axes[1].plot(ell, Ka * y / L2, "o-", ms=2.5, lw=1.2, color=c, label=lab)
        if key == "mean":
            s = 1.96 * np.array([float(q["se"]) for q in r])
            axes[0].fill_between(ell, y - s, y + s, color=c, alpha=0.15, lw=0)
            axes[1].fill_between(ell, Ka * (y - s) / L2, Ka * (y + s) / L2, color=c, alpha=0.15, lw=0)
    axes[0].plot(ell, L2 / Ka, "k--", lw=1, label=r"$\log t_{\ell+2}/\mathcal{K}_{\inf}$")
    axes[1].axhline(1, color="k", ls="--", lw=1)
    axes[0].set_ylabel("count of $a$ at $t_\\ell$")
    axes[1].set_ylabel(r"count $\times\ \mathcal{K}_{\inf}/\log t_{\ell+2}$")
    for ax in axes:
        ax.set_xlabel("batch $\\ell$")
        ax.set_xticks(range(2, 16, 2))
    axes[0].legend(fontsize=6.8, frameon=False)
    top = max(float(q["mean"]) for q in rows if q["learner"] == "no end known" and int(q["ell"]) >= 2)
    axes[0].set_ylim(0, 1.15 * top)
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig2_counts.pdf"))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--figures", action="store_true")
    ap.add_argument("--only", type=int, default=0)
    args = ap.parse_args()
    os.makedirs(RES, exist_ok=True)
    if not args.figures:
        if args.only in (0, 2):
            run2()
        if args.only in (0, 1):
            run1()
    if os.path.exists(os.path.join(RES, "regret.csv")) and os.path.exists(os.path.join(RES, "counts.csv")):
        figures()
