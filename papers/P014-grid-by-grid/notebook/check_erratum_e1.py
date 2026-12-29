"""Erratum E1 of P014: when does TwoAhead with three ends known pay for its nets? (Figure fig:regret)

    python3 check_erratum_e1.py > results/check_erratum_e1.txt      # a few seconds

1. The nets of Definition def:informed on the grid of the figure, and which ones are cut.
2. The saved curves (results/regret.csv): regret of TwoAhead minus regret of IMED, mean and median.
3. The runs of the figure again (same seed), up to the end of the nets of the long batch: pulls of the
   sub-optimal arms, and the round at which every arm but the leader has its target.
"""
import csv
import math
import os

import numpy as np

import experiments as e

TA3, IMED = "TwoAhead, three ends known", "IMED (frozen)"
STOP = 438                               # a round of regret.csv, after the 2 * 90 first rounds of the long batch


def nets():
    print("1. Nets of TA_3 on the grid 8, 16, ..., 256, 6400, 12800, ...")
    K = len(e.MEANS1)
    for ell in range(1, 8):              # U_{ell+1} is computed at the end t_ell, for batch ell+1
        h, B = math.log(e.GRID1[ell + 1]), e.GRID1[ell] - e.GRID1[ell - 1]
        full, net = math.ceil(h * h), e.fitted_net(h, B, K)
        print("   batch %d = (%d, %d]: ceil(h^2) = %d, floor(B/(2K)) = %d, net %d%s"
              % (ell + 1, e.GRID1[ell - 1], e.GRID1[ell], full, B // (2 * K), net, " (cut)" if net < full else ""))


def curves():
    print("2. Saved curves: mean (median)")
    val = {(r["algorithm"], int(r["t"])): (float(r["mean"]), float(r["median"])) for r in e.read("regret.csv")}
    extra = {}
    for t in (256, STOP, 6400, 100000):
        a, b = val[TA3, t], val[IMED, t]
        extra[t] = (a[0] - b[0], a[1] - b[1])
        print("   t = %6d: TA_3 %.1f (%.1f), IMED %.1f (%.1f), difference %.1f (%.1f)" % ((t,) + a + b + extra[t]))
    for i, name in enumerate(["means", "medians"]):
        print("   share of the final difference of the %s that arises between 256 and %d: %.0f%%"
              % (name, STOP, 100 * (extra[STOP][i] - extra[256][i]) / extra[100000][i]))
    return val


def replay(val):
    """The loop of experiments.simulate, stopped at STOP, with the counts kept."""
    print("3. The %d runs of the figure again, up to t = %d" % (e.R1, STOP))
    atoms, probs = e.ex.bernoulli(e.MEANS1)
    means, rng, K = np.array(e.MEANS1), np.random.default_rng(e.SEED), len(e.MEANS1)
    perm = np.argsort(rng.random((e.R1, K)), axis=1)
    pr, gap = probs[perm], (means.max() - means)[perm]
    alg = e.TwoAhead(K, atoms, e.GRID1, 3, None)
    N, rows, seen = np.zeros((e.R1, K), dtype=np.int64), np.arange(e.R1), []
    Nobs, C, filled = N.copy(), np.zeros((e.R1, K, 2), dtype=np.int64), np.zeros(e.R1, dtype=int)
    for t in range(1, STOP + 1):
        if t > 256:                      # rounds of the long batch where some target is not reached yet
            filled[(N < alg.targets(t)).any(axis=1)] = t
        N[rows, alg.act(t, N)] += 1
        if t in (256, STOP):
            reg = (N * gap).sum(axis=1)
            assert abs(reg.mean() - val[TA3, t][0]) < 1e-3 and abs(np.median(reg) - val[TA3, t][1]) < 1e-3
            sub = N[gap > 0]
            print("   t = %d: regret as in regret.csv; pulls of a sub-optimal arm: mean %.1f, median %g"
                  % (t, sub.mean(), np.median(sub)))
        if t in e.GRID1:
            C += rng.multinomial(N - Nobs, pr)
            Nobs = N.copy()
            seen.append(t)
            alg.end_batch(len(seen), list(seen), N.copy(), C.copy())
            if t == 256:
                opened = ~alg.rejected & alg.notleader
                print("   t = 256: %d of the %d arms that are not the leader are open; sub-optimal leader in %d runs"
                      % (opened.sum(), alg.notleader.sum(), (gap[rows, alg.leader] > 0).sum()))
    print("   last round of the long batch given to an arm below its target: median %g, largest %d"
          % (np.median(filled), filled.max()))
    print("   smallest number of pulls of an open arm at t = %d: %d" % (STOP, N[opened].min()))


if __name__ == "__main__":
    nets()
    replay(curves())
    with open(os.path.join(e.RES, "wrong_leader.txt")) as f:
        print("4. " + f.read().splitlines()[1])
