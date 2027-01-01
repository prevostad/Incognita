"""Checks for thm:testing (an insurance is a test), on two Bernoulli arms, and for thm:simulator; phi = arm 1.

1. constants: the inequalities between numerical constants of the proof, on a grid.
2. from_learner: part (i). Explore-then-commit is turned into a test; frequency of its errors.
3. simulator: thm:simulator. Random finite classes of Bernoulli arms: the programme, the errors of the plan.
4. switch: part (ii). Test-and-Switch, with a sequential test for two arms; regret against the two bounds.
Run: python3 testing.py   (about one minute)
"""
import numpy as np
from scipy.optimize import linprog
from math import ceil, floor, log, log2, sqrt

rng = np.random.default_rng(20270101)


def constants():
    bad = tot = 0
    for T in np.unique(np.round(np.geomspace(3, 1e12, 400))):
        L = log(T)
        k = ceil(8 * L)
        for B in np.geomspace(sqrt(T), T, 25):
            J = floor(log2(T / B) + 1e-12)
            checks = [k <= 9 * L, J + 1 <= 1.7 * L, J + 2 <= 3 * L, 2 * (J + 1) * k <= 31 * L * L,
                      8 * k * B + 2 * B + sqrt(T * L) + 3 <= 77 * L * B, 4 * B + sqrt(T * L) + 2 <= 77 * L * B]
            bad += sum(not c for c in checks)
            tot += len(checks)
    print(f"constants: {bad} violations of {tot}")


def from_learner(T=10**9, runs=4000):
    """Explore-then-commit: n0 pulls of each arm, then the best empirical one."""
    n0 = int(T ** (2 / 3))
    C = 2.0 * n0                       # bound of its regret, checked below
    for h in (66 * C / T, 1.0):
        h = min(h, 1.0)
        m = ceil(32 * C / h)
        worst = [0.0, 0.0]
        for gap in (0.0, -0.02, -0.5, h / 2, h):   # mean of arm 2 minus mean of arm 1, scaled below
            mu1 = 0.5 - gap / 2
            mu2 = 0.5 + gap / 2
            x1 = rng.binomial(n0, mu1, runs)
            x2 = rng.binomial(n0, mu2, runs)
            two = x2 > x1
            rest = m - 2 * n0
            r = x1 + x2 + rng.binomial(rest, np.where(two, mu2, mu1))
            D = r - rng.binomial(m, mu1, runs)
            alarm = np.mean(D >= m * h / 2)
            reg = n0 * abs(gap) + (T - 2 * n0) * abs(gap) * np.mean(two != (gap > 0))
            assert reg <= C
            if gap <= 0:
                worst[0] = max(worst[0], alarm)
            elif gap >= h:
                worst[1] = max(worst[1], 1 - alarm)
        print(f"part (i), h={h:.3f}, m={m}: false alarms {worst[0]:.4f}, missed {worst[1]:.4f} (allowed 0.25)")


def kl(p, q):
    return p * np.log(p / q) + (1 - p) * np.log((1 - p) / (1 - q))


def plan(e, bad, n):
    """Least cost of w >= 0 with sum w <= n and evidence log(3)/2 against each row of bad."""
    res = linprog(e[0] - e, A_ub=np.vstack([-kl(e, bad), np.ones(len(e))]),
                  b_ub=np.r_[-np.full(len(bad), log(3) / 2), n], method="highs-ds")
    return res.x if res.status == 0 else None


def simulator(D=8, draws=4000, classes=60):
    """Means in [0.27, 0.73], so gamma = 1 is suitable (log(0.73/0.27) < 1)."""
    gamma = 1.0
    worst = {"false": 0.0, "missed": 0.0}
    viol = solved = 0
    shrink = []
    for c in range(classes):
        N = int(rng.choice([2, 5, 30, 200]))
        h = float(rng.choice([0.05, 0.1, 0.2]))
        e = rng.uniform(0.27, 0.48, D)
        e[0] = 0.5
        other = np.tile(e, (N - 1, 1))
        for row in other:                # one to three arms of the simulator are wrong, one of them beats phi by h
            arms = rng.choice(np.arange(1, D), size=rng.integers(1, 4), replace=False)
            row[arms] = rng.uniform(0.27, 0.5, len(arms))
            row[arms[0]] = 0.5 + h + rng.uniform(0, 0.02)
        w = plan(e, other, 1e6)
        if w is None:
            continue
        solved += 1
        for scale, key in ((11 * gamma * log(4 * N), True), (11 * gamma * log(4 * N) / 12, False)):
            rounds, p = ceil(scale * w.sum()), np.maximum(w, 0) / np.maximum(w, 0).sum()
            n = rng.multinomial(rounds, p, draws)   # the random plan
            def lam(mean, k):
                x = rng.binomial(n, mean)
                return x @ np.log(e / other[k]) + (n - x) @ np.log((1 - e) / (1 - other[k]))
            x = rng.binomial(n, e)
            L1 = np.log(e / other)
            L0 = np.log((1 - e) / (1 - other))
            alarm = ((x @ L1.T + (n - x) @ L0.T) <= 0).any(axis=1).mean()
            missed = max((lam(other[k], k) > 0).mean() for k in range(min(N - 1, 30)))
            if key:
                worst["false"] = max(worst["false"], alarm)
                worst["missed"] = max(worst["missed"], missed)
            else:
                shrink.append((alarm, missed))
        # Step 3: the divergence against the affinity
        rho = np.sqrt(e * other) + np.sqrt((1 - e) * (1 - other))
        viol += int((kl(e, other) > 2 * (2 + gamma) * (1 - rho) + 1e-12).sum())
    g = np.array(shrink)
    print(f"simulator: {solved} classes, false alarms {worst['false']:.4f}, missed {worst['missed']:.4f} (allowed 0.25); "
          f"violations of Step 3: {viol}")
    print(f"  with a twelve times smaller plan: false alarms up to {g[:, 0].max():.2f}, missed up to {g[:, 1].max():.2f}")


def one_test(h, n, mu1, mu2):
    """Alternate the arms 2 and 1; stop early if arm 2 looks worse. Returns alarm, pulls of arm 2, sum of rewards."""
    q = n // 2
    y2 = rng.random(q) < mu2
    y1 = rng.random(q) < mu1
    S = np.cumsum(y2.astype(np.int32) - y1)
    low = np.nonzero(S <= -0.8 / h)[0]
    if len(low):
        q2 = int(low[0]) + 1
        alarm = False
    else:
        q2 = q
        alarm = S[-1] >= q * h / 2
    reward = int(y2[:q2].sum()) + rng.binomial(n - q2, mu1)
    return alarm, q2, reward


def switch(T=2**28, B=None, gaps=(0.0, -3e-4, -3e-3, -0.03, -0.6, 3e-3, 0.03, 0.1, 0.13, 0.3, 0.6), runs=1):
    B = B or 3.0 * sqrt(T)
    L = log(T)
    k = ceil(8 * L)
    J = floor(log2(T / B))
    lam = B + sqrt(T * L)
    err = {}
    prem = cover = 0.0
    for gap in gaps:
        mu1, mu2 = 0.5 - gap / 2, 0.5 + gap / 2
        loss = max(gap, 0.0)           # of arm 1
        regs, stops = [], []
        for _ in range(runs):
            t = 0
            reg = D = 0.0
            stop = None
            for j in range(J + 1):
                n = floor(B * 2**j)
                votes = done = 0
                for _ in range(k):
                    if t + 2 * n > T:  # the last copies do not fit: phi is played, a cost at most the one below
                        break
                    a, q2, rew = one_test(2.0**-j, n, mu1, mu2)
                    votes += a
                    done += 1
                    t += 2 * n
                    D += rng.binomial(n, mu1) - rew
                    reg += q2 * max(-gap, 0) + (2 * n - q2) * loss
                    if D >= lam:
                        stop = ("control", j)
                        break
                if gap <= 0 or gap >= 2.0**-j:
                    e = err.setdefault((j, gap <= 0), [0, 0])
                    e[0] += votes if gap <= 0 else done - votes
                    e[1] += done
                if stop is None and done == k and votes >= k / 2:
                    stop = ("tests", j)
                if stop or done < k:
                    break
            reg += min(B, (T - t) * abs(gap)) if stop else (T - t) * loss
            regs.append(reg)
            stops.append(stop)
        if gap <= 0:
            prem = max(prem, max(regs))
        cover = max(cover, max(regs))
        print(f"  gap {gap:+.4f}: regret {max(regs):10.0f}, of phi {loss * T:10.0f}, stop {stops[0]}")
    wrong = max(a / b for a, b in err.values() if b)
    print(f"part (ii), T=2^{log2(T):.0f}, B={B:.0f}, J={J}, k={k}: largest error of a test {wrong:.3f} (allowed 0.25)")
    print(f"  largest regret in a safe environment {prem:.0f}; T/B = {T / B:.0f}; 31 L^2 T/B = {31 * L * L * T / B:.0f}")
    print(f"  largest regret {cover:.0f} = {cover / (L * B):.1f} L B (allowed 80 L B)")


if __name__ == "__main__":
    constants()
    from_learner()
    simulator()
    switch()
