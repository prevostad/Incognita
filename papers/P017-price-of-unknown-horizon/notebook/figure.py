"""Figure of Section "Numerical experiments", from results.json and results_lag.json (made by sim.py).
Usage: python3 figure.py   (writes worst_case.pdf next to this script)"""
import json
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

from sim import summary

here = Path(__file__).resolve().parent
runs = {r["policy"]: r for r in json.loads((here / "results.json").read_text())}


def pool(p, q):
    """Pool two simulations of the same policy, on the same gaps and checkpoints."""
    assert p["gaps"] == q["gaps"] and [u[0] for u in p["checks"]] == [u[0] for u in q["checks"]]
    a, b = p["runs"], q["runs"]
    checks = []
    for (n, m1, s1), (_, m2, s2) in zip(p["checks"], q["checks"]):
        m = [(a * x + b * y) / (a + b) for x, y in zip(m1, m2)]
        s = [((a * u) ** 2 + (b * v) ** 2) ** 0.5 / (a + b) for u, v in zip(s1, s2)]
        checks.append([n, m, s])
    return dict(p, runs=a + b, checks=checks)


# all 20000 runs per gap of the threshold rule: the 4000 of results.json and the 16000 of results_lag.json
runs["lag"] = pool(runs["lag"], json.loads((here / "results_lag.json").read_text()))
for key, r in runs.items():
    w = summary(r, 100)
    print(key, r["runs"], len(r["gaps"]), "min %.3f max %.3f last %.3f" % (min(u[1] for u in w), max(u[1] for u in w), w[-1][1]),
          "max standard error %.4f" % max(u[2] for u in w), "worst gap sqrt(n): %.1f to %.1f" % (min(u[3] for u in w), max(u[3] for u in w)))
INK, SOFT, GRID = "#191919", "#666666", "#e7e7e7"
series = [("lag", "Threshold rule (not covered by the theorems)", "#257de0", "Threshold rule", 0.0),
          ("ts", "Thompson sampling", "#f47230", "Thompson", 0.025),
          ("imed", "IMED", "#00b894", "IMED", -0.025),
          ("moss", "MOSS-anytime", "#f2a600", "MOSS-anytime", 0.0),
          ("klucb", "KL-UCB", "#ee7fac", "KL-UCB", 0.0)]
plt.rcParams.update({"font.family": "sans-serif", "font.size": 9, "text.color": INK, "axes.labelcolor": SOFT,
                     "xtick.color": SOFT, "ytick.color": SOFT, "pdf.fonttype": 42})
fig, ax = plt.subplots(figsize=(6.6, 3.7))
for key, label, col, short, dy in series:
    w = summary(runs[key], 100)
    n = [u[0] for u in w]
    v = [u[1] for u in w]
    ax.fill_between(n, [u[1] - 2 * u[2] for u in w], [u[1] + 2 * u[2] for u in w], color=col, alpha=0.18, lw=0)
    ax.plot(n, v, color=col, lw=2, label=label, solid_capstyle="round")
    ax.text(n[-1] * 1.05, v[-1] + dy, short, color=INK, va="center", fontsize=8)
ax.axhline(0.637, color=SOFT, lw=1.2, ls=(0, (5, 3)), label="Known horizon, numerical value 0.637")
ax.text(1.05e4, 0.62, "Known horizon", color=INK, va="center", fontsize=8)
ax.set_xscale("log")
ax.set_xlim(100, 1e4)
ax.set_ylim(0.5, 1.4)
ax.set_xlabel("round n (logarithmic scale)")
ax.set_ylabel(r"largest regret over the gaps, divided by $\sqrt{n}$")
ax.grid(axis="y", color=GRID, lw=0.7)
ax.set_axisbelow(True)
for s in ("top", "right", "left"):
    ax.spines[s].set_visible(False)
ax.spines["bottom"].set_color("#c2c2c2")
ax.tick_params(length=0)
ax.legend(loc="upper center", bbox_to_anchor=(0.55, 1.2), ncol=2, frameon=False, fontsize=8)
fig.savefig(here / "worst_case.pdf", bbox_inches="tight")