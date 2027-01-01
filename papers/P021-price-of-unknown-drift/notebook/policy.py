"""Simulation of the rounds before the alarm of Trust-and-Inspect (def:inspect, thm:context-insurance and
thm:smooth-insurance).

Usage: python3 policy.py > policy.txt      (about one minute, 4 processes)

Only the inspected contexts are simulated, so the horizon can be large. In each context x there are K = 3 arms with the
gaps 0, a(x), 0.3. The base learner B plays the arm of gap a(x) in a given window of rounds, and the best arm elsewhere.
The numbers of visits of x, separately for the rounds of B and the rounds of inspection, are drawn on a grid of times
(Poisson increments). The Bernoulli rewards of all the cycles are drawn, and Rule 3 is applied to them. The alarm
(Rule 4) is checked at the times of the grid.
Reported: average loss of B per round over h, frequency of the alarm, mean time of the alarm over T, regret before the
alarm over h T, and cost of the inspections (bound of the proof: 56 K L^2 / h).
The last part recomputes the numerical constants of the proof on a grid of (S, K, T, h).
"""
import math
from multiprocessing import Pool
import numpy as np

S, K, T, RUNS = 1000, 3, 10 ** 9, 20
L = math.log(K * T)
H = 1.02 * L * math.sqrt(S * K / T)
GRID = np.unique(np.concatenate([np.geomspace(1e3, T, 600), np.linspace(T / 600, T, 600)]))


def inspect(delta, gaps, px, window, rng):
    """One context. Returns (time of the alarm or inf, cost of the inspection on the grid of times)."""
    steps = np.diff(GRID, prepend=0.0)
    lo, hi = window[0] * T, window[1] * T
    wrong = np.clip(np.minimum(GRID, hi) - np.maximum(GRID - steps, lo), 0, None)
    n_wrong = np.cumsum(rng.poisson(px / 2 * wrong))
    n_right = np.cumsum(rng.poisson(px / 2 * (steps - wrong)))
    n_insp = np.cumsum(rng.poisson(px / 2 * steps))
    N = math.ceil(112 * L / delta ** 2)
    n = np.arange(1, N + 1)
    w = np.sqrt(3 * L / n)
    mean = np.array([np.cumsum(rng.random(N) < 0.8 - g, dtype=np.int64) / n for g in gaps])
    last = np.full(K, N)                                    # number of cycles of each arm
    hat = np.zeros(K)
    active = list(range(K))
    start = 0
    while len(active) > 1:
        best = mean[active, start:].max(0)
        out = [(np.flatnonzero(best - mean[k, start:] > 2 * w[start:]), k) for k in active]
        out = [(start + o[0], k) for o, k in out if len(o)]
        if not out:
            break
        start, k = min(out)
        last[k], hat[k] = start + 1, w[start]
        active.remove(k)
    if len(active) == 1:
        last[active[0]] = last.min() if K == 1 else max(last[j] for j in range(K) if j != active[0])
    # cycles -> visits of inspection -> times of the grid
    visits = np.array([np.minimum(last, c).sum() for c in last])
    discarded = [(k, np.searchsorted(n_insp, visits[k])) for k in range(K) if hat[k] > 0]
    lam = np.zeros(len(GRID))
    for k, j in discarded:
        played = n_wrong if k == 1 else (n_right if k == 0 else 0)
        lam[j:] += hat[k] * (played[j:] if k < 2 else 0)
    total = n_wrong + n_right + n_insp
    ok = np.flatnonzero((lam > 0) & (lam * GRID * 58 >= delta * T * total))
    cost = sum(g * c for g, c in zip(gaps, last)) * np.minimum(1, n_insp / max(visits.max(), 1))
    return (GRID[ok[0]] if len(ok) else math.inf), cost


def case(job):
    law, name, a, share, window, seed = job
    rng = np.random.default_rng(seed)
    p = np.ones(S) / S if law == "uniform" else (1 / np.arange(1, S + 1)) / (1 / np.arange(1, S + 1)).sum()
    res = []
    for _ in range(RUNS):
        gap = np.full(S, a)
        bad = np.ones(S, bool)
        if share < 1:                                       # B is wrong on contexts of total probability about share
            order = rng.permutation(S)
            bad[order[np.cumsum(p[order]) > share]] = False
        v = a * p[bad].sum()
        prec = {}
        for i, x in enumerate(rng.choice(S, size=int(1 / H), p=p), 1):
            prec.setdefault(int(x), i * H)
        out = [inspect(d, (0.0, gap[x], 0.3), p[x], window if bad[x] else (0, 0), rng) for x, d in prec.items()]
        tau = min(o[0] for o in out)
        t = min(tau, T)
        j = np.searchsorted(GRID, t)
        loss = v * max(0.0, min(t, window[1] * T) - window[0] * T)
        insp = sum(o[1][min(j, len(GRID) - 1)] for o in out)
        res.append((v * (window[1] - window[0]) / H, tau < math.inf, t / T, (loss + insp) / (H * T), insp))
    r = np.array(res)
    m = r.mean(0)
    return (f"  {law:8s} {name:44s}: loss/h {m[0]:6.2f}  alarm {m[1]:.2f}  tau/T {m[2]:.3f}  regret/(hT) {m[3]:.3f} "
            f"(max {r[:, 3].max():.3f})  inspections {m[4]:.3g}")


def constants():
    bad = count = 0
    for s in (1, 2, 10, 10 ** 3, 10 ** 6):
        for k in (2, 3, 10, 1000):
            for t in (3, 10, 10 ** 3, 10 ** 6, 10 ** 9, 10 ** 15):
                l = math.log(k * t)
                h0 = l * math.sqrt(s * k / t)
                for h in (h0, 2 * h0, 1.0):
                    if not h0 <= h <= 1:
                        continue
                    m = int(1 / h)
                    tests = [1 + math.log(m) <= l, m <= math.sqrt(t),
                             2 * m / (k * t ** 2) + 3 * m / (k ** 4 * t ** 3) + m / (k ** 2 * t ** 3) <= 1 / t,
                             3 * math.sqrt(3 * 112) * l + 1 <= 56 * l, 27 * l + 1 <= 28 * l,
                             m + 1 + 57 * k * l * l / h <= 60 * k * l * l / h,
                             56 * k * l / h * (1 + math.log(m)) + 186 * k * l / h ** 2 * h / (250 * l) <= 57 * k * l * l / h,
                             1 / h + 2 + 32 * math.sqrt(s * k * l * t) + 2 * h * t + 57 * k * l * l / h
                             + 114 * math.sqrt(s * k * t) + 3 * h * t / (500 * l) + 1 <= 150 * h * t]
                    bad += sum(not x for x in tests)
                    count += len(tests)
    tests = [134 * 114 <= 15300, 134 * 115 <= 15500, 0.87 / 116 >= 1 / 134, 1 / (250 * math.log(6)) <= 0.13 / 58, 3 * math.sqrt(22 / 21) <= 4.3, 0.63 / 4 - 0.003 / 2 >= 0.155, 0.155 / 4.3 >= 1 / 29]
    for k in (2, 10):                                       # cells of thm:smooth-insurance
        for t in (10, 10 ** 4, 10 ** 9):
            for d in (1, 2, 5):
                for gamma in (0.3, 1.0):
                    r = (k / t) ** (gamma / (2 * gamma + d))
                    n = math.ceil((t / k) ** (1 / (2 * gamma + d)))
                    tests += [n ** -gamma <= r * (1 + 1e-9), math.sqrt(n ** d * k / t) <= 2 ** (d / 2) * r * (1 + 1e-9)]
    return f"constants of the proof: {bad + sum(not x for x in tests)} violations of {count + len(tests)}"


def main():
    print(f"S={S}, K={K}, T={T:.0e}, h={H:.4f}, m={int(1 / H)}, {RUNS} runs; 56 K L^2/h = {56 * K * L * L / H:.3g}")
    kinds = [("always right, a = 0.3", 0.3, 1, (0, 0)), ("always right, a = h", H, 1, (0, 0)),
             ("always wrong, a = h", H, 1, (0, 1)), ("always wrong, a = 4h", 4 * H, 1, (0, 1)),
             ("always wrong, a = 10h", 10 * H, 1, (0, 1)),
             ("wrong on 10% of the contexts, a = 0.4", 0.4, 0.1, (0, 1)),
             ("wrong on 40% of the contexts, a = 0.4", 0.4, 0.4, (0, 1)),
             ("wrong in the first 0.1% of the rounds, a = 10h", 10 * H, 1, (0, 0.001)),
             ("wrong in the last half, a = 10h", 10 * H, 1, (0.5, 1))]
    jobs = [(law, *k, 1000 * i + j) for i, law in enumerate(("uniform", "Zipf")) for j, k in enumerate(kinds)]
    with Pool(3) as pool:
        for line in pool.imap(case, jobs, chunksize=1):
            print(line, flush=True)
    print(constants())


if __name__ == "__main__":
    main()
