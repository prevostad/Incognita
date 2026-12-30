"""Numerical experiments of P019 (Section "Numerical experiments").

    python3 experiments.py            # runs everything (four processes), writes results/ and the figures
    python3 experiments.py --figures  # redraws the figures from results/

Two arms; arm 1 is the sub-optimal arm a, arm 0 the optimal arm. The learner Lift(box) is run exactly
as in Definition def:lift: reward stacks, chains of duels read on the stacks (so the dependence between
levels and pairs is the true one), and the levels of the models M_3 and M_0. Inside a long batch the
counts have a closed form, so the ends can be as large as exp(1500); short batches are run round by round.
"""
import argparse
import csv
import math
import multiprocessing
import os

import numpy as np
from scipy.special import log_ndtr

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
SEED = 20261230
RUNS = 200
BETA = 3.0
EPS = 0.1
LMAX = 1500.0                            # the last end is below exp(1500)
CAP = 690.0                              # exp(CAP) stands for every larger number of pulls


# ------------------------------------------------------------------ grids
def grid(kind):
    """Logarithms of the ends: those below LMAX, then three more. The ends are integers; the rounding
    is applied to the ends below exp(20), where it matters."""
    f = (lambda l: 5.0 * l ** 1.5) if kind == "x1" else (lambda l: 5.0 * 1.5 ** (l - 1))
    L = [f(l) for l in range(1, 60)]
    L = [math.log(math.ceil(math.exp(v))) if v < 20 else v for v in L]
    n = sum(v <= LMAX for v in L)
    return L[:n + 3], n


# ------------------------------------------------------------------ parameters of the duels
def b_(i):
    return BETA + math.log(i) / 16.0


def T_(i):
    return math.ceil(math.exp(b_(i)))


def eta_(i):
    return b_(i) ** -0.5


def m_(i):
    return math.ceil((1 + 2 * eta_(i)) * i / b_(i))


def V_(i):
    return 4 * m_(i) * T_(i)


def J_(i):
    return math.ceil(math.sqrt(i))


# ------------------------------------------------------------------ boxes (two arms, vectorised on runs)
def klb(p, q):
    with np.errstate(divide="ignore", invalid="ignore"):
        x = np.where(p > 0, p * np.log(p / q), 0.0)
        y = np.where(p < 1, (1 - p) * np.log((1 - p) / (1 - q)), 0.0)
    return x + y


class IMEDBox:
    """IMED of Honda and Takemura (2015), Bernoulli divergence. Ties: the first arm."""
    init = 1

    def choose(self, n, s, q, t):
        p = s / n
        best = p.max(axis=1, keepdims=True)
        d = np.where(p >= best, 0.0, klb(p, best))
        return np.argmin(n * d + np.log(n), axis=1)


class CHKBox:
    """The index policy of Cowan, Honda and Katehakis (2018), (13); three first samples per arm."""
    init = 3

    def choose(self, n, s, q, t):
        p = s / n
        sd = np.sqrt(np.maximum(q / n - p * p, 0.0))
        return np.argmax(p + sd * np.sqrt(np.maximum(t ** (2.0 / (n - 2)) - 1.0, 0.0)), axis=1)


class Duels:
    """Chains of duels on the stacks X[arm] (runs x samples)."""

    def __init__(self, box, X):
        self.box, self.X, self.R = box, X, X[0].shape[0]
        self.rows = np.arange(self.R)
        self.state = {}                       # (i, c, d) -> [offsets, Y list, Z list]

    def chain(self, i, c, d, count):
        """Y (pulls of the box's arm 1, fed by c) and Z (verdict 'c below d') of the first duels.
        The boxes are deterministic, so the chain depends on the level i only through T_i: it is
        computed once for all the levels with the same T_i."""
        T = T_(i)
        st = self.state.setdefault((T, c, d), [np.zeros((self.R, 2), dtype=np.int64), [], []])
        off = st[0]
        while len(st[1]) < count:
            n = np.zeros((self.R, 2), dtype=np.int64)
            s, q = np.zeros((self.R, 2)), np.zeros((self.R, 2))
            for t in range(T):
                if t < 2 * self.box.init:
                    A = np.full(self.R, t % 2)
                else:
                    A = self.box.choose(n, s, q, t)
                pos = off[self.rows, A] + n[self.rows, A]
                # beyond the end of the stack the value is irrelevant: such a chain is never used
                x = np.where(A == 0, self.X[c][self.rows, np.minimum(pos, self.X[c].shape[1] - 1)],
                             self.X[d][self.rows, np.minimum(pos, self.X[d].shape[1] - 1)])
                n[self.rows, A] += 1
                s[self.rows, A] += x
                q[self.rows, A] += x * x
            off += n
            st[1].append(n[:, 0].copy())
            st[2].append(n[:, 0] <= T / 2)
        return np.array(st[1][:count]), np.array(st[2][:count])


# ------------------------------------------------------------------ the learner Lift
def levels(model, L, n):
    """Test levels i_k, first and last round level of batch k+1, and the round level as a function of
    the round. The thinned grid keeps every end of the two grids: each end is >= twice the previous one."""
    if model == 3:
        ik = [math.ceil(L[k + 2]) for k in range(n)]
        lam = [math.ceil(L[k + 3]) for k in range(n)]
        return ik, lam, lam, lambda k, t: lam[k]
    xh = [1.0] + [L[k] / L[k - 1] for k in range(1, n)]
    prev = [1]                                # level at the end of batch k (first batch: 1)

    def fun(k, lt):
        return max(prev[k], math.ceil((1 + EPS) * xh[k] ** 2 * lt))

    first, ik = [], [1]
    for k in range(n):
        first.append(fun(k, math.log(math.exp(L[k]) + 1) if L[k] < CAP else L[k]))
        ik.append(fun(k, math.log(math.floor(math.exp(L[k + 1]) / 2) + 1) if L[k + 1] < CAP
                      else L[k + 1] - math.log(2)))
        prev.append(fun(k, L[k + 1]))
    return ik[:n], first, prev[1:], lambda k, t: fun(k, math.log(t))


def length(L, k):
    """Length of batch k+1, capped (only its order of magnitude matters when it is that long)."""
    return math.exp(min(L[k + 1], CAP)) - (math.exp(L[k]) if L[k] < CAP - 1 else 0.0)


def first_batch(L, R):
    t = round(math.exp(L[0]))
    N = np.zeros((R, 2))
    N[:, 0], N[:, 1] = (t + 1) // 2, t // 2
    return N


def lift(box, X, L, n, model):
    """Counts of the two arms at the ends exp(L[0]), exp(L[1]), ... of the batches."""
    R = X[0].shape[0]
    duels, rows = Duels(box, X), np.arange(R)
    ik, lam_start, lam_end, lam_at = levels(model, L, n)
    N = first_batch(L, R)
    out, lead_out = [N.copy()], []
    for k in range(n - 1):
        i, l = ik[k], lam_end[k]
        W = N >= V_(i)
        lead = np.where(W[:, 0], 0, np.where(W[:, 1], 1, 0))
        both = W.all(axis=1)
        if both.any():
            _, Z = duels.chain(i, 0, 1, 4 * m_(i))
            lead = np.where(both, np.where(Z.sum(axis=0) > 2 * m_(i), 1, 0), lead)
        other = 1 - lead
        plans = {j: np.full(R, float(V_(j))) for j in range(lam_start[k], l + 1)}
        for c in (0, 1):                      # c = the arm that is not the leader, d = the leader
            d, m = 1 - c, m_(i)
            sel = (other == c) & W[:, d]
            if not sel.any():
                continue
            Y, Z = duels.chain(i, c, d, m)
            rej = sel & (Z.sum(axis=0) >= (1 - eta_(i)) * m) & (Y.sum(axis=0) <= N[:, c])
            if not rej.any():
                continue
            for j in plans:
                Yj, _ = duels.chain(j, c, d, J_(j))
                ok = rej & (Yj.sum(axis=0) <= N[:, c]) & (J_(j) * T_(j) <= N[:, d])
                plans[j] = np.where(ok, np.minimum(V_(j), m_(j) * (Yj.mean(axis=0) + 2)), plans[j])
        B = length(L, k)
        if B < 6 * V_(l):                     # short batch: round by round
            N, t0 = N.copy(), round(math.exp(L[k]))
            for t in range(t0 + 1, round(math.exp(L[k + 1])) + 1):
                j = lam_at(k, t)
                need = np.full((R, 2), float(V_(j)))
                need[rows, other] = plans[j]
                low = N < need
                pick = np.argmin(np.where(low, N, np.inf), axis=1)
                N[rows, np.where(low.any(axis=1), pick, lead)] += 1
        else:                                 # long batch: every target of the batch is met
            target = np.ceil(np.max(list(plans.values()), axis=0))
            new = N.copy()
            new[rows, other] = np.maximum(N[rows, other], target)
            new[rows, lead] += B - (new[rows, other] - N[rows, other])
            N = new
        out.append(N.copy())
        lead_out.append(int((lead == 1).sum()))
    return np.array(out), lead_out


# ------------------------------------------------------------------ published algorithms, batched
def bisect_other(f, lo, hi):
    """Largest value of the count of the other arm at which it is still preferred."""
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        ok = f(mid)
        lo, hi = np.where(ok, mid, lo), np.where(ok, hi, mid)
    return lo


def frozen(name, law, L, n, rng, R):
    """Baselines with the statistics frozen at the last batch end and the current counts."""
    N = first_batch(L, R)
    S, Q = np.zeros((R, 2)), np.zeros((R, 2))
    law.observe(rng, N, S, Q)
    out, rows = [N.copy()], np.arange(R)
    for k in range(n - 1):
        l1, B, mean = L[k + 1], length(L, k), S / N
        if name == "ts":                      # Gaussian prior N(0,1), as Kalkanli and Ozgur (2021)
            mu, sd = S / (1 + N), 1 / np.sqrt(1 + N)
            z = (mu[:, 1] - mu[:, 0]) / np.sqrt(sd[:, 0] ** 2 + sd[:, 1] ** 2)
            small = np.where(z < 0, z, -z)    # count of the less likely arm (Poisson for long batches)
            e = np.exp(np.minimum(l1 + np.log1p(-math.exp(L[k] - l1)) + log_ndtr(small), CAP))
            cnt = np.where(e < 1e15, rng.poisson(np.minimum(e, 1e15)), e) if B > 1e6 \
                else rng.binomial(round(B), np.exp(log_ndtr(small)))
            cnt = np.minimum(cnt, B)
            add = np.stack([np.where(z < 0, B - cnt, cnt), np.where(z < 0, cnt, B - cnt)], axis=1)
        else:
            lead = np.argmax(mean, axis=1)
            other = 1 - lead
            if name == "imed":
                kd = klb(mean[rows, other], mean[rows, lead])

                def pref(y):
                    with np.errstate(invalid="ignore"):
                        return y * kd + np.log(y) < np.log(np.maximum(math.exp(l1) - y, 1.0) if l1 < CAP else np.exp(CAP)) \
                            + max(0.0, l1 - CAP)
            else:                             # chk
                sd = np.sqrt(np.maximum(Q / N - mean ** 2, 0.0))

                def idx(arm, y):
                    with np.errstate(over="ignore"):
                        return mean[rows, arm] + sd[rows, arm] * np.sqrt(np.expm1(2 * l1 / (y - 2)))

                def pref(y):
                    return idx(other, y) > idx(lead, np.maximum(math.exp(min(l1, CAP)) - y, 3.0))
            N0 = N[rows, other]
            y = bisect_other(pref, N0.copy(), np.minimum(N0 + B, N0 + 1e9))
            y = np.where(pref(N0), np.ceil(y), N0)
            a = np.minimum(y - N0, B)
            add = np.zeros((R, 2))
            add[rows, other], add[rows, lead] = a, B - a
        law.observe(rng, add, S, Q)
        N = N + add
        out.append(N.copy())
    return np.array(out)


def binom(rng, n, p):
    """Binomial draws; normal approximation above 10^15 trials."""
    big = n > 1e15
    return np.where(big, n * p + np.sqrt(n * p * (1 - p)) * rng.standard_normal(len(n)),
                    rng.binomial(np.where(big, 0, n).astype(np.int64), p))


class Bern:
    label, box, frozen_name = "bernoulli", IMEDBox, "imed"
    p = (0.8, 0.4)
    K_a = 0.4 * math.log(0.4 / 0.8) + 0.6 * math.log(0.6 / 0.2)

    def stacks(self, rng, R, n):
        return [(rng.random((R, n), dtype=np.float32) < q).astype(np.float32) for q in self.p]

    def observe(self, rng, add, S, Q):
        for c in (0, 1):
            s = binom(rng, add[:, c], self.p[c])
            S[:, c] += s
            Q[:, c] += s


class Gauss:
    label, box, frozen_name = "gaussian", CHKBox, "chk"
    mu, sd = (1.0, 0.0), (1.0, 0.7)
    K_a = 0.5 * math.log(1 + (1.0 / 0.7) ** 2)

    def stacks(self, rng, R, n):
        return [np.float32(m) + np.float32(s) * rng.standard_normal((R, n), dtype=np.float32)
                for m, s in zip(self.mu, self.sd)]

    def observe(self, rng, add, S, Q):
        for c in (0, 1):
            n = np.maximum(add[:, c], 0.0)
            z = rng.standard_normal(len(n)) * np.sqrt(n)
            chi = 2 * rng.standard_gamma(np.maximum(n - 1, 1e-12) / 2) * (n > 1)
            s = n * self.mu[c] + self.sd[c] * z
            S[:, c] += np.where(n > 0, s, 0.0)
            Q[:, c] += np.where(n > 0, self.sd[c] ** 2 * chi + s * (s / np.maximum(n, 1)), 0.0)


LAWS = {"bernoulli": Bern, "gaussian": Gauss}
LEARNERS = ["lift3", "lift0", "frozen", "ts"]
NAMES = {"lift3": "Lift, three ends known", "lift0": "Lift, no end known", "ts": "Thompson (batched)"}
FROZEN = {"bernoulli": "IMED (frozen)", "gaussian": "CHK (frozen)"}


def job(args):
    lawname, gname, learner = args
    law = LAWS[lawname]()
    L, n = grid(gname)
    rng = np.random.default_rng([SEED, LEARNERS.index(learner), int(gname == "x15"), int(lawname == "gaussian")])
    wrong = None
    if learner.startswith("lift"):
        model = int(learner[-1])
        ik, _, last, _ = levels(model, L, n)
        size = V_(max(last[:n - 1] + ik[:n - 1])) + 1     # no larger level is ever used
        out, wrong = lift(law.box(), law.stacks(rng, RUNS, size), L, n, model)
    else:
        out = frozen(law.frozen_name if learner == "frozen" else "ts", law, L, n, rng, RUNS)
    rows = []
    for k in range(n):
        a = out[k, :, 1]
        se = (a / a.max()).std(ddof=1) * a.max() / math.sqrt(RUNS)
        rows.append([lawname, gname, learner, k + 1, round(L[k], 4), "%.6g" % a.mean(), "%.4g" % se,
                     "%.6g" % np.median(a), round(L[k + 2] / law.K_a, 4),
                     "" if wrong is None or k == 0 else wrong[k - 1]])
    print(args, "done", flush=True)
    return rows


def run():
    jobs = [(a, b, c) for c in reversed(LEARNERS[:2]) for b in ("x15", "x1") for a in LAWS] \
        + [(a, b, c) for c in LEARNERS[2:] for a in LAWS for b in ("x15", "x1")]
    with multiprocessing.Pool(4) as pool:
        res = pool.map(job, jobs, chunksize=1)
    with open(os.path.join(RES, "counts.csv"), "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["law", "grid", "learner", "ell", "log_t", "mean", "se", "median", "benchmark",
                    "runs_with_wrong_leader_in_the_batch"])
        for r in res:
            w.writerows(r)


# ------------------------------------------------------------------ figures
YMAX = 5e4
COL = {"lift3": "#257de0", "lift0": "#f47230", "frozen": "#00b894", "ts": "#6a4ce2"}
STY = {"lift3": "-", "lift0": "-", "frozen": "--", "ts": "-."}


def figures():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.edgecolor": "#666666", "xtick.color": "#666666", "ytick.color": "#666666"})
    with open(os.path.join(RES, "counts.csv")) as f:
        rows = list(csv.DictReader(f))
    for law in LAWS:
        fig, axes = plt.subplots(1, 2, figsize=(7.4, 3.3), sharey=True)
        for ax, gname, title in zip(axes, ("x1", "x15"), (r"$\log t_\ell\approx5\,\ell^{3/2}$, limit $x=1$",
                                                          r"$t_{\ell+1}\approx t_\ell^{3/2}$, limit $x=3/2$")):
            for key in LEARNERS:
                r = [q for q in rows if q["law"] == law and q["grid"] == gname and q["learner"] == key]
                t = np.array([float(q["log_t"]) for q in r])
                y, s = (np.array([float(q[c]) for q in r]) for c in ("mean", "se"))
                out = np.flatnonzero(y > YMAX)       # a curve stops at its first point out of the frame
                if len(out):
                    t, y, s = t[:out[0] + 1], y[:out[0] + 1], s[:out[0] + 1]
                    s[-1] = 0.0
                ax.plot(t, y, STY[key], color=COL[key], lw=1.7, marker="o", ms=3,
                        label=NAMES.get(key, FROZEN[law]))
                ax.fill_between(t, np.maximum(y - 1.96 * s, 1), y + 1.96 * s, color=COL[key], alpha=0.18, lw=0)
            ax.plot([float(q["log_t"]) for q in r], [float(q["benchmark"]) for q in r], color="#191919", lw=1.2, ls=":",
                    label=r"$\log t_{\ell+2}/K_a$")
            ax.set_xscale("log")
            ax.set_yscale("log")
            ax.set_ylim(20, YMAX)
            ax.set_xlabel(r"$\log t_\ell$")
            ax.set_title(title, fontsize=9)
            ax.grid(axis="y", color="0.92", lw=0.6)
        axes[0].set_ylabel(r"mean count of $a$ at $t_\ell$")
        fig.tight_layout(rect=(0, 0.08, 1, 1))
        fig.legend(*axes[0].get_legend_handles_labels(), loc="lower center", ncol=5, fontsize=7.5,
                   frameon=False, columnspacing=1.2)
        fig.savefig(os.path.join(HERE, "fig_%s.pdf" % law))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--figures", action="store_true")
    args = ap.parse_args()
    os.makedirs(RES, exist_ok=True)
    if not args.figures:
        run()
    figures()
