"""Figure of the section "Numerical experiments" of P013: mean N_2(t) against t (log axis),
band +- 2 standard errors, from the outputs of sim13.py and sim_refined13.py
(out_*.txt for c = 25, out5_*.txt for c = 5). Two panels: c = 25 and c = 5.
Writes fig_counts.pdf and prints the means (summary13.txt is this output)."""
import glob
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

CHECK = [10, 20, 50, 100, 200, 300, 500, 1000, 2000, 3000]
NAMES = {"klucb": "empirical KL-UCB (Cappe et al., 2013)",
         "kltr": "KL-UCB-Transfer (Prevost et al., 2026)",
         "rtv": "Rounded-Transfer$_2$, TV (fixed grid)",
         "rfast": "Rounded-Transfer$^+$, TV (refined grid)"}
COLORS = {"klucb": "#1b6ca8", "kltr": "#d17a00", "rtv": "#2a9d4b", "rfast": "#7b2cbf"}
STYLES = {"klucb": "-", "kltr": "--", "rtv": "-.", "rfast": "-"}


def load(pattern):
    data = {}
    for f in sorted(glob.glob(pattern)):
        for line in open(f):
            p = line.split()
            if len(p) != 3 + len(CHECK):
                continue
            data.setdefault(p[0], []).append([int(v) for v in p[3:]])
    return data


fig, axes = plt.subplots(1, 2, figsize=(9.4, 3.8), sharey=True)
lines_out = []
for ax, (c, pattern) in zip(axes, [(25, "out_*.txt"), (5, "out5_*.txt")]):
    data = load(pattern)
    hdr = "c = %d (N' = %d)" % (c, int(np.floor(c * np.log(3000))))
    print(hdr)
    lines_out.append(hdr)
    for algo in ["klucb", "kltr", "rtv", "rfast"]:
        if algo not in data:
            continue
        A = np.array(data[algo], dtype=float)
        m = A.mean(axis=0)
        se = A.std(axis=0, ddof=1) / np.sqrt(A.shape[0])
        lw = 2.0 if algo == "rfast" else 1.5
        ax.plot(CHECK, m, color=COLORS[algo], ls=STYLES[algo], lw=lw, label=f"{NAMES[algo]}")
        ax.fill_between(CHECK, m - 2 * se, m + 2 * se, color=COLORS[algo], alpha=0.16, lw=0)
        row = f"{algo:5s} {A.shape[0]:2d} " + " ".join(f"{v:.1f}" for v in m) + f" | se at T: {se[-1]:.1f}"
        print(row)
        lines_out.append(row)
    ax.set_xscale("log")
    ax.set_xlabel("round $t$")
    ax.set_title("$N'_k=\\lfloor %d\\log T\\rfloor$" % c, fontsize=10)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
axes[0].set_ylabel("mean number of pulls of arm 2")
axes[0].legend(fontsize=7.6, frameon=True, facecolor="white", framealpha=0.9, edgecolor="none", loc="upper left")
fig.tight_layout()
fig.savefig("fig_counts.pdf")
with open("summary13.txt", "w") as f:
    f.write("\n".join(lines_out) + "\n")
