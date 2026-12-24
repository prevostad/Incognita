"""Numerical experiments of P012 (figures of Section "Numerical experiments").

Class Theta_p = {theta, lambda}, two arms:
  arm 1: Bernoulli(1/2) in both instances;
  arm 2: Dirac at 0 under theta, Bernoulli(p) under lambda, p = 3/4.
Grids: t_l = ceil(exp(log(4) * x**(l-1))), l >= 1, kept while t_l <= 1e18.

Algorithms, all batched (statistics frozen at the last batch end):
  FEML(w, eps): the learner of the paper, w = (0, 1/log(1/(1-p))), eps = 0.1
                (computed exactly: under theta its trajectory is deterministic; under lambda its
                expected regret is computed in closed form, see the paper's Section 6);
  IMED:  the index of Honda and Takemura (2015) with frozen statistics (the IMED phase of HY in P000),
         simulated exactly, event by event inside each batch;
  TS:    Thompson sampling of Kalkanli and Ozgur (2021, Algorithm 1): Gaussian prior and
         likelihood, posterior frozen at the batch end; simulated exactly batch by batch: the number
         of pulls of arm 2 in a batch is Binomial(B, q), q the probability that its sample exceeds
         that of arm 1 (a normal tail).

Run: python3 simulate.py   (about one minute; writes results.csv, fig_counts.pdf, fig_slope.pdf)
"""
import csv
import math
import os

import numpy as np
from scipy.special import log_ndtr

HERE = os.path.dirname(os.path.abspath(__file__))
P = 0.75
K2 = math.log(1.0 / (1.0 - P))          # KL(theta_2, lambda_2) = Chernoff coefficient at s = 1
W2 = 1.0 / K2                           # covering weight of arm 2
EPS = 0.1
RUNS = 200
SEED = 20261219
TMAX = 10**18


def grid(x):
    ends = []
    l = 1
    while True:
        t = math.ceil(math.exp(math.log(4.0) * x ** (l - 1)))
        if t > TMAX:
            break
        if ends and t <= ends[-1]:
            t = ends[-1] + 1
        ends.append(t)
        l += 1
    return ends


# ----------------------------------------------------------------------------- FEML under theta
def feml_theta(ends):
    """Counts of arm 2 at the batch ends, under theta (deterministic)."""
    n2 = ends[0] // 2  # batch 1: round robin 1,2,1,2,...; arm 2 gets floor(t_1/2) pulls
    out = [n2]
    phibar = -math.inf
    for l in range(1, len(ends)):
        tl, tnext = ends[l - 1], ends[l]
        Ll = math.log(tl)
        B = tnext - tl
        if B <= 2_000_000:
            for t in range(tl + 1, tnext + 1):
                phibar = max(phibar, math.log(t) ** 2 / Ll)
                if n2 < math.ceil((1 + EPS) * W2 * phibar):
                    n2 += 1
        else:
            phibar = max(phibar, math.log(tnext) ** 2 / Ll)
            target = math.ceil((1 + EPS) * W2 * phibar)
            assert target - n2 <= B // 2
            n2 = max(n2, target)
        out.append(n2)
    return out


def feml_lambda_regret(ends, n2_theta):
    """Expected regret at the batch ends under lambda, in closed form."""
    gap = P - 0.5
    pulls1 = ends[0] - ends[0] // 2
    reg = [gap * pulls1]
    acc = gap * pulls1
    for l in range(1, len(ends)):
        B = ends[l] - ends[l - 1]
        forced = n2_theta[l] - n2_theta[l - 1]
        acc += gap * (1 - P) ** n2_theta[l - 1] * (B - forced)
        reg.append(acc)
    return reg


# ----------------------------------------------------------------------------- IMED under theta
def imed_theta(ends, rng):
    t1 = ends[0]
    n1, n2 = t1 - t1 // 2, t1 // 2
    s1 = int(rng.binomial(n1, 0.5))
    out = [n2]
    for l in range(1, len(ends)):
        B = ends[l] - ends[l - 1]
        mu1 = s1 / n1
        # frozen statistics: arm 2 has the empirical law delta_0 (mean 0)
        if mu1 >= 1.0:
            khat = math.inf
        else:
            khat = math.log(1.0 / (1.0 - mu1))
        # leader: arm 1 (mean mu1 >= 0 = mean of arm 2; ties go to arm 1)
        added1 = 0
        r = B
        while r > 0:
            # arm 2 is pulled iff n2*khat + log n2 < log n1, i.e. n1 > n2*exp(n2*khat)
            if khat == math.inf:
                thr = math.inf
            else:
                e = n2 * khat + math.log(n2)
                thr = math.floor(math.exp(e)) + 1 if e < 60 else math.inf
            if n1 >= thr:
                n2 += 1
                r -= 1
            else:
                m = r if thr == math.inf else min(r, int(thr - n1))
                n1 += m
                added1 += m
                r -= m
        s1 += int(rng.binomial(added1, 0.5))
        out.append(n2)
    return out


# ----------------------------------------------------------------------------- TS under theta
def ts_theta(ends, rng):
    """Algorithm 1 of Kalkanli and Ozgur (2021): theta_i ~ N(mu_i, 1/(1+N_i)) with
    mu_i = (sum of the rewards of i)/(1+N_i), both frozen at the last batch end."""
    t1 = ends[0]
    n1, n2 = t1 - t1 // 2, t1 // 2
    s1 = int(rng.binomial(n1, 0.5))
    out = [n2]
    for l in range(1, len(ends)):
        B = ends[l] - ends[l - 1]
        m1, v1 = s1 / (1 + n1), 1.0 / (1 + n1)
        m2, v2 = 0.0, 1.0 / (1 + n2)  # under theta the second arm only gives zeros
        # P(N(m2, v2) > N(m1, v1)) = P(Z > (m1 - m2)/sqrt(v1 + v2)), Z standard normal
        q = math.exp(log_ndtr(-(m1 - m2) / math.sqrt(v1 + v2)))
        k = int(rng.binomial(B, q))
        n2 += k
        n1 += B - k
        s1 += int(rng.binomial(B - k, 0.5))
        out.append(n2)
    return out


def mc(fun, ends, rng):
    arr = np.array([fun(ends, rng) for _ in range(RUNS)], dtype=float)
    return arr.mean(axis=0), arr.std(axis=0, ddof=1) / math.sqrt(RUNS)


def main():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    rng = np.random.default_rng(SEED)
    rows = []
    xs = [1.25, 1.5, 2.0, 2.5, 3.0]
    last = {}
    for x in xs:
        ends = grid(x)
        L = np.log(np.array(ends, dtype=float))
        f = feml_theta(ends)
        fl = feml_lambda_regret(ends, f)
        im, ims = mc(imed_theta, ends, rng)
        ts, tss = mc(ts_theta, ends, rng)
        for i, t in enumerate(ends):
            rows.append(dict(x=x, l=i + 1, t=t, logt=L[i], feml=f[i], feml_lambda_regret=fl[i],
                             imed=im[i], imed_se=ims[i], ts=ts[i], ts_se=tss[i]))
        last[x] = (L[-1], f[-1], im[-1], ims[-1], ts[-1], tss[-1])
        if x == 2.0:
            fig, ax = plt.subplots(figsize=(6.2, 4.0))
            ll = np.linspace(L[0], L[-1], 200)
            ax.plot(ll, x * ll / K2, "k:", lw=1, label=r"$x\,\log t/\mathrm{KL}$ (lower bound)")
            ax.plot(ll, x * x * ll / K2, "k--", lw=1, label=r"$x^2\log t/\mathrm{KL}$")
            ax.plot(L, f, "o-", color="#1f5fa8", label="FEML (this paper)")
            ax.errorbar(L, im, yerr=2 * ims, fmt="s-", color="#c2571a", ms=4, capsize=2,
                        label="IMED, frozen statistics")
            ax.errorbar(L, ts, yerr=2 * tss, fmt="^-", color="#3d8b3d", ms=4, capsize=2,
                        label="Thompson sampling, frozen posterior")
            ax.set_yscale("log")
            ax.set_xlabel(r"$\log t_\ell$ (batch ends)")
            ax.set_ylabel(r"$\mathbb{E}[N_2(t_\ell)]$ under $\theta$")
            ax.legend(fontsize=8, loc="upper left")
            fig.tight_layout()
            fig.savefig(os.path.join(HERE, "fig_counts.pdf"))
            plt.close(fig)
    fig, ax = plt.subplots(figsize=(6.2, 4.0))
    xx = np.linspace(1.0, 3.1, 100)
    ax.plot(xx, xx / K2, "k:", lw=1, label=r"$x/\mathrm{KL}$ (lower bound)")
    ax.plot(xx, (1 + EPS) * xx / K2, "k-", lw=0.8, label=r"$(1+\varepsilon)\,x/\mathrm{KL}$ (upper bound for FEML)")
    ax.plot(xx, xx * xx / K2, "k--", lw=1, label=r"$x^2/\mathrm{KL}$")
    ax.plot(xs, [last[x][1] / last[x][0] for x in xs], "o", color="#1f5fa8", label="FEML (this paper)")
    ax.errorbar(xs, [last[x][2] / last[x][0] for x in xs], yerr=[2 * last[x][3] / last[x][0] for x in xs],
                fmt="s", color="#c2571a", ms=4, capsize=2, label="IMED, frozen statistics")
    ax.set_xlabel(r"$x$")
    ax.set_ylabel(r"$\mathbb{E}[N_2(t_\ell)]/\log t_\ell$ at the last end $\leq 10^{18}$")
    ax.legend(fontsize=8, loc="upper left")
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig_slope.pdf"))
    plt.close(fig)
    with open(os.path.join(HERE, "results.csv"), "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        for r in rows:
            w.writerow({k: (f"{v:.6g}" if isinstance(v, float) else v) for k, v in r.items()})
    for x in xs:
        Lx, f, im, ims, ts, tss = last[x]
        print(f"x={x}: log t={Lx:.2f}  FEML/log t={f/Lx:.3f}  IMED/log t={im/Lx:.3f}+-{2*ims/Lx:.3f}"
              f"  TS/log t={ts/Lx:.3g}+-{2*tss/Lx:.2g}  x/KL={x/K2:.3f}  x^2/KL={x*x/K2:.3f}")


if __name__ == "__main__":
    main()
