"""Sanity check of the sharing of a short batch (Theorem thm:allgrids, Corollary cor:logbatch), three arms.

    python3 check_sharing.py      # a few seconds; writes results/sharing.txt

Learner Prepare on the sub-grid that skips u_n: in the last rounds of a batch the arms other than the
played one are pulled one after the other, by decreasing empirical mean. The counts have a closed form
given the statistics at the start of the batch. Not used in the paper. We compare the regret at u_n,
divided by log u_n, with v(nu), and with the same learner when the order of the arms is reversed.
Batch ends are Python integers; rewards of more than 10^15 rounds use a normal approximation.
"""
import math
import os

import numpy as np

from check_prepare import kl, successes

P = (0.8, 0.5, 0.3)
GAPS = tuple(P[0] - p for p in P)
RUNS = 400
X, C = 1.5, 2.0


def value(kinf):
    """v(nu): the program of cor:logbatch, solved by hand (largest gaps first)."""
    left, total = C, 0.0
    for a in sorted((1, 2), key=lambda c: -GAPS[c]):
        post = min(left, (X * X - X) / kinf[a])
        left -= post
        total += GAPS[a] * (X * X / kinf[a] - post)
    return total


def grid_logbatch(blocks):
    """Sub-grid (u_n replaced by v_n) and the skipped ends, by rank of v_n."""
    ends, skipped = [8], {}
    for n in range(1, blocks + 1):
        u = ends[-1]
        v = u + math.ceil(C * math.log(u))
        w = math.isqrt(v ** 3)
        z = math.isqrt(w ** 3)
        if n > 1:
            ends[-1] = v
            skipped[len(ends)] = u
        else:
            ends.append(v)
        ends += [w, z] + [z * 2 ** i for i in range(1, n + 1)]
    return [0] + ends, skipped


def run(grid, skipped, rng, sign):
    n, k = len(grid), len(P)
    lt = [0.0] + [math.log(t) for t in grid[1:]]
    psi = [0.0] + [lt[min(j + 2, n - 1)] for j in range(1, n)]
    gam = [1.0, 1.0, 1.0] + [1 + lt[j - 2] for j in range(3, n)]     # as in the proof of thm:allgrids
    net = [0, 1] + [max(1, min(math.ceil(gam[j] * psi[j]), (grid[j] - grid[j - 1]) // (2 * k))) for j in range(2, n)]
    N = [grid[1] // k + (1 if c < grid[1] % k else 0) for c in range(k)]
    S = [successes(rng, N[c], P[c]) for c in range(k)]
    out = {}
    for j in range(1, n - 3):
        mean = [S[c] / N[c] for c in range(k)]
        cand = [c for c in range(k) if N[c] >= net[j]]
        assert cand
        play = max(cand, key=lambda c: (mean[c], -c))
        pulls = [0] * k
        for c in range(k):
            if c == play:
                continue
            q = kl(mean[c], mean[play])
            z = net[j + 1]
            if N[c] * q >= psi[j]:
                z = min(z, math.ceil((1 + psi[j] ** (-1 / 3)) * psi[j + 1] / q))
            pulls[c] = max(z - N[c], 0)
        length = grid[j + 1] - grid[j]
        assert sum(pulls) <= length
        pulls[play] = length - sum(pulls)
        if j + 1 in skipped:                      # counts at the skipped end: remove the last rounds
            left, at = grid[j + 1] - skipped[j + 1], [N[c] + pulls[c] for c in range(k)]
            order = sorted((c for c in range(k) if c != play), key=lambda c: sign * mean[c])
            for c in order + [play]:              # from the last round backwards
                back = min(left, pulls[c])
                at[c] -= back
                left -= back
            out[j + 1] = sum(GAPS[c] * at[c] for c in range(k))
        for c in range(k):
            S[c] += successes(rng, pulls[c], P[c])
            N[c] += pulls[c]
    return out


def main():
    kinf = [math.inf] + [kl(P[c], P[0]) for c in (1, 2)]
    v = value(kinf)
    grid, skipped = grid_logbatch(7)
    res = {}
    for name, sign in (("largest gaps last", 1), ("reversed order", -1)):
        rng = np.random.default_rng(20261224)
        runs = [run(grid, skipped, rng, sign) for _ in range(RUNS)]
        res[name] = {j: float(np.median([r[j] for r in runs])) / math.log(skipped[j]) for j in runs[0]}
    full = X * X * sum(GAPS[a] / kinf[a] for a in (1, 2))
    lines = ["means %s, x = %.1f, c = %.1f, medians over %d runs" % (P, X, C, RUNS),
             "v(nu) = %.3f; without postponed pulls %.3f" % (v, full)]
    for j in sorted(res["largest gaps last"]):
        lines.append("  u_n = %.2e: R(u_n)/log u_n = %.3f (largest gaps last), %.3f (reversed order)" %
                     (skipped[j], res["largest gaps last"][j], res["reversed order"][j]))
    text = "\n".join(lines) + "\n"
    print(text)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "sharing.txt"), "w") as f:
        f.write(text)


if __name__ == "__main__":
    main()
