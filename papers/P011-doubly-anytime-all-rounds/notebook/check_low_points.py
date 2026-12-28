"""Where the ratio (mean count of a) / log t is low within each batch, from the saved results.

Reads results/profile.csv and results/postponed.csv (nothing is simulated again) and prints, for each
curve and each batch (t_l, t_{l+1}]: the ratio at the last checkpoint <= t_l, at the first checkpoint
of the batch, the maximum, then the minimum after the maximum, the ratio at the last checkpoint of the
batch, and the minimum over the whole batch with its round.

Run: python3 check_low_points.py > results/check_low_points.txt
"""
import csv
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def ends(prefix, x, horizon):
    g = list(prefix)
    while g[-1] < horizon:
        g.append(math.ceil(g[-1] ** x))
    return g


def load(name):
    with open(os.path.join(HERE, "results", name), newline="") as f:
        rows = list(csv.reader(f))
    head, body = rows[0], [[float(v) if v else math.nan for v in r] for r in rows[1:]]
    t = [int(r[0]) for r in body]
    return t, {h[:-5]: [r[j] / math.log(s) for r, s in zip(body, t)]
               for j, h in enumerate(head) if h.endswith("|mean")}


def report(name, grid_of):
    t, curves = load(name)
    for curve, r in curves.items():
        g = grid_of(curve)
        print(f"\n{name}: {curve}")
        print("  batch                 before    first (t)            max (t)              "
              "min after max (t)    last (t)             min of batch (t)")
        for lo, hi in zip(g, g[1:]):
            idx = [i for i, s in enumerate(t) if lo < s <= hi and not math.isnan(r[i])]
            if lo < 23 or not idx:
                continue
            prev = [i for i, s in enumerate(t) if s <= lo]
            top = max(idx, key=lambda i: r[i])
            low = min((i for i in idx if i >= top), key=lambda i: r[i])
            bot = min(idx, key=lambda i: r[i])
            cell = lambda i: f"{r[i]:6.3f} ({t[i]})".ljust(21)
            print(f"  {f'({lo},{hi}]':21} {r[prev[-1]]:6.3f}   "
                  + cell(idx[0]) + cell(top) + cell(low) + cell(idx[-1]) + cell(bot))


report("profile.csv", lambda c: ends([8], 1.5, 2e5))
report("postponed.csv", lambda c: ends([8], 1.3, 3e7) if c.startswith("(b)")
       else ends([8, 23, 111, 1170, 7713], 1.5, 3e7) if c.startswith("(c)")
       else ends([8], 1.5, 3e7))
