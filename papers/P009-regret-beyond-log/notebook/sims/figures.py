"""Figures and summary of section sec:examples, from the outputs ../out/*.npz of campaign.py.

    python figures.py        ->  ../figures/fig_regret.pdf, fig_profile.pdf, fig_worst.pdf, ../out/summary.txt
"""
import glob, math, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "out")
FIG = os.path.join(HERE, "..", "figures")
ALGS = ("MA-3", "UCB-R", "KL-UCB-switch", "MOSS", "TS", "IMED", "ADA-UCB")
FROZEN = ("MA-3", "KL-UCB-switch", "MOSS")
# categorical slots in fixed order (validated reference palette, adjacent pairs); the two algorithms of the paper
# first; secondary encoding by marker and line style, legend on every figure
COL = {"MA-3": "#2a78d6", "UCB-R": "#eb6834", "KL-UCB-switch": "#1baf7a", "MOSS": "#eda100", "TS": "#e87ba4",
       "IMED": "#008300", "ADA-UCB": "#6250d6"}
MRK = {"MA-3": "o", "UCB-R": "s", "KL-UCB-switch": "^", "MOSS": "v", "TS": "D", "IMED": "P", "ADA-UCB": "X"}
LS = {"MA-3": "-", "UCB-R": "-", "KL-UCB-switch": "--", "MOSS": "--", "TS": "-.", "IMED": ":",
      "ADA-UCB": (0, (4, 1, 1, 1, 1, 1))}
LW = {"MA-3": 1.6, "UCB-R": 1.6}
LABEL = {"MA-3": "MA-3", "UCB-R": "UCB-R", "KL-UCB-switch": "KL-UCB-switch", "MOSS": "MOSS",
         "TS": "Thompson sampling", "IMED": "IMED", "ADA-UCB": "ADA-UCB"}
INK, MUTED, GRID = "#0b0b0b", "#52514e", "#dcdad5"
Z = 1.96

plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 8, "axes.titlesize": 8,
                     "axes.labelsize": 8, "legend.fontsize": 7, "xtick.labelsize": 7, "ytick.labelsize": 7,
                     "axes.edgecolor": MUTED, "axes.linewidth": 0.6, "xtick.color": MUTED, "ytick.color": MUTED,
                     "axes.labelcolor": INK, "pdf.fonttype": 42, "lines.linewidth": 1.1})


def load(name):
    p = os.path.join(OUT, name + ".npz")
    return dict(np.load(p, allow_pickle=True)) if os.path.exists(p) else None


def style(ax):
    ax.grid(True, which="major", color=GRID, lw=0.4)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)


REF_STYLE = {"log T": (0, (6, 2)), "any": (0, (3, 1.5, 1, 1.5)), "lead": (0, (1, 1.5))}
REF_LABEL = {"log T": r"$\log T$", "any": r"$\log T-\frac{1}{2}\log\log T$",
             "lead": r"$\log T-\frac{3}{2}\log\log T-\log\log\log T$"}


def ref_proxies(keys):
    from matplotlib.lines import Line2D
    return [Line2D([], [], color=MUTED, lw=0.8, ls=REF_STYLE[k]) for k in keys], [REF_LABEL[k] for k in keys]


def no_minor_labels(ax):
    from matplotlib.ticker import NullFormatter
    ax.xaxis.set_minor_formatter(NullFormatter())


def save(fig, name):
    fig.savefig(os.path.join(FIG, name), metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def refs(T):
    L = math.log(T)
    return {"log T": L, "lead": L - 1.5 * math.log(L) - math.log(math.log(L)), "any": L - 0.5 * math.log(L)}


def nc(gaps, EN, se):
    f = gaps ** 2 / 2.0
    return f * (EN - 1.0), f * se


# ------------------------------------------------------------------------------------------ figure 1
def fig_regret(summary):
    insts = [("hard2", r"$K=2$, gap $0.26\approx3/\log T$"),
             ("geo10", r"$K=10$, gaps from $1/\log T$ to $1$"),
             ("minimax10", r"$K=10$, gaps $2\sqrt{K/T}$")]
    fig, axs = plt.subplots(1, 3, figsize=(6.5, 2.3), constrained_layout=True)
    for ax, (nm, title) in zip(axs, insts):
        for a in ALGS:
            d = load(f"curve_{nm}_{a}")
            if d is None:
                continue
            t, m, s = d["t"], d["regret"], d["regret_se"]
            ax.fill_between(t, m - Z * s, m + Z * s, color=COL[a], alpha=0.18, lw=0)
            ax.plot(t, m, color=COL[a], ls=LS[a], lw=LW.get(a, 1.0), label=LABEL[a])
            summary.append(f"fig1 {nm:10s} {a:14s} R_T = {m[-1]:9.1f} +- {Z * s[-1]:6.1f}  (R = {int(d['R'])} runs)")
        ax.set_xscale("log")
        ax.set_xlabel("round $t$")
        ax.set_title(title)
        style(ax)
    axs[0].set_ylabel("regret $R_t$")
    h, l = axs[0].get_legend_handles_labels()
    fig.legend(h, l, loc="outside lower center", ncol=4, frameon=False)
    save(fig, "fig_regret.pdf")


# ------------------------------------------------------------------------------------------ figure 2
def profile_panel(ax, K, T, summary, legend_store):
    r = refs(T)
    if K == 2:
        d = load(f"ts_K2_T{T}")
        if d is not None:
            g = d["gaps"]
            for a in FROZEN:
                y, s = nc(g, d[f"{a}|EN"], d[f"{a}|EN_se"])
                ax.fill_between(g, y - Z * s, y + Z * s, color=COL[a], alpha=0.25, lw=0)
                ln, = ax.plot(g, y, color=COL[a], ls=LS[a], lw=LW.get(a, 1.0), label=LABEL[a])
                legend_store.setdefault(a, ln)
    for a in ALGS:
        d = load(f"mc_K{K}_T{T}_{a}")
        if d is None:
            continue
        g = d["gaps"]
        y, s = nc(g, d["EN"], d["EN_se"])
        if K == 2 and a in FROZEN:          # direct simulation of a frozen index: check of the exact computation
            ax.errorbar(g, y, yerr=Z * s, fmt=MRK[a], ms=3, mfc="none", mec=COL[a], ecolor=COL[a], elinewidth=0.6,
                        capsize=0, lw=0)
            continue
        e = ax.errorbar(g, y, yerr=Z * s, fmt=MRK[a], ms=2.8, color=COL[a], ls=LS[a], lw=LW.get(a, 0.9),
                        elinewidth=0.6, capsize=0, label=LABEL[a])
        legend_store.setdefault(a, e)
    ax.axhline(r["log T"], color=MUTED, lw=0.7, ls=REF_STYLE["log T"])
    ax.axhline(r["lead"], color=MUTED, lw=0.7, ls=REF_STYLE["lead"])
    ax.axhline(r["any"], color=MUTED, lw=0.7, ls=REF_STYLE["any"])
    for xv in (math.sqrt(K / T), 1.0 / math.log(T)):
        ax.axvline(xv, color="#b9b6ae", lw=0.7, zorder=0)
    ax.set_xscale("log")
    no_minor_labels(ax)
    ax.set_title(f"$K={K}$, $T=10^{{{int(round(math.log10(T)))}}}$" if T in (1000, 10000, 100000)
                 else f"$K={K}$, $T={T}$")
    style(ax)


def fig_profile(summary):
    fig, axs = plt.subplots(2, 3, figsize=(6.5, 4.4), constrained_layout=True, sharey="col")
    store = {}
    for i, K in enumerate((2, 10)):
        for j, T in enumerate((1000, 10000, 100000)):
            profile_panel(axs[i, j], K, T, summary, store)
            axs[i, j].set_xlabel(r"gap $\Delta$")
        axs[i, 0].set_ylabel(r"$\frac{\Delta^2}{2}\,(\mathbb{E}[N_a(T)]-1)$")
    hs = [store[a] for a in ALGS if a in store]
    ls = [LABEL[a] for a in ALGS if a in store]
    ph, pl = ref_proxies(("log T", "any", "lead"))
    fig.legend(hs + ph, ls + pl, loc="outside lower center", ncol=5, frameon=False)
    save(fig, "fig_profile.pdf")


# ------------------------------------------------------------------------------------------ figure 3
def worst_cases(summary):
    """Worst case over the gaps, per algorithm and horizon: normalised count (K = 2) and regret / sqrt(KT)."""
    W = {}
    for K, Ts in ((2, (1000, 3162, 10000, 31623, 100000)), (10, (1000, 10000, 100000))):
        for T in Ts:
            if K == 2:
                d = load(f"ts_K2_T{T}")
                if d is not None:
                    g = d["gaps"]
                    for a in FROZEN:
                        y, s = nc(g, d[f"{a}|EN"], d[f"{a}|EN_se"])
                        i = int(np.argmax(y))
                        rg = g * d[f"{a}|EN"] / math.sqrt(K * T)
                        k = int(np.argmax(rg))
                        h = int(np.argmin(np.abs(g - 3.0 / math.log(T))))
                        W[(K, T, a)] = dict(nc=y[i], nc_se=s[i], nc_gap=g[i], mm=rg[k],
                                            mm_se=g[k] * d[f"{a}|EN_se"][k] / math.sqrt(K * T), mm_gap=g[k],
                                            hard=y[h], hard_se=s[h],
                                            src="exact", brk=float(np.max(g ** 2 / 2 * (d[f"{a}|EN_hi"] - d[f"{a}|EN_lo"]))))
            for a in ALGS:
                if K == 2 and a in FROZEN and (K, T, a) in W:
                    continue
                d = load(f"mc_K{K}_T{T}_{a}")
                if d is None:
                    continue
                g = d["gaps"]
                y, s = nc(g, d["EN"], d["EN_se"])
                i = int(np.argmax(y))
                rg = d["regret"] / math.sqrt(K * T)
                k = int(np.argmax(rg))
                h = int(np.argmin(np.abs(g - 3.0 / math.log(T))))
                W[(K, T, a)] = dict(nc=y[i], nc_se=s[i], nc_gap=g[i], mm=rg[k], mm_se=d["regret_se"][k] / math.sqrt(K * T),
                                    mm_gap=g[k], hard=y[h], hard_se=s[h], src="sim")
    for key in sorted(W):
        v = W[key]
        summary.append(f"worst K={key[0]:2d} T={key[1]:6d} {key[2]:14s} [{v['src']}] max nc = {v['nc']:6.2f} +- {Z * v['nc_se']:.2f}"
                       f" at gap {v['nc_gap']:.4f} | lead {refs(key[1])['lead']:.2f} logT {math.log(key[1]):.2f}"
                       f" | at 3/logT {v['hard']:6.2f} +- {Z * v['hard_se']:.2f}"
                       f" | max R/sqrt(KT) = {v['mm']:.3f} +- {Z * v['mm_se']:.3f} at gap {v['mm_gap']:.4f}"
                       + (f" | quadrature bracket {v['brk']:.3f}" if 'brk' in v else ""))
    return W


def ref_curves(ax):
    tt = np.logspace(3, 5, 50)
    L = np.log(tt)
    ax.plot(tt, L, color=MUTED, lw=0.7, ls=REF_STYLE["log T"])
    ax.plot(tt, L - 0.5 * np.log(L), color=MUTED, lw=0.7, ls=REF_STYLE["any"])
    ax.plot(tt, L - 1.5 * np.log(L) - np.log(np.log(L)), color=MUTED, lw=0.7, ls=REF_STYLE["lead"])


def fig_worst(W):
    fig, axs = plt.subplots(1, 3, figsize=(6.5, 2.6), constrained_layout=True)
    Ts = np.array([1000, 3162, 10000, 31623, 100000])
    for ax, key, sekey, title in ((axs[0], "hard", "hard_se", r"$K=2$, gap $3/\log T$"),
                                  (axs[1], "nc", "nc_se", r"$K=2$, maximum over the gaps")):
        ref_curves(ax)
        for a in ALGS:
            pts = [(T, W[(2, T, a)]) for T in Ts if (2, T, a) in W]
            if not pts:
                continue
            x = np.array([p[0] for p in pts]); y = np.array([p[1][key] for p in pts]); s = np.array([p[1][sekey] for p in pts])
            ax.errorbar(x, y, yerr=Z * s, fmt=MRK[a], ms=3, color=COL[a], ls=LS[a], lw=LW.get(a, 1.0), elinewidth=0.6,
                        capsize=0, label=LABEL[a])
        ax.set_xscale("log")
        ax.set_xlabel("horizon $T$")
        ax.set_title(title)
        style(ax)
    axs[0].set_ylabel(r"$\frac{\Delta^2}{2}(\mathbb{E}[N_a(T)]-1)$")
    ax = axs[2]
    for a in ALGS:
        for K in (2, 10):
            Tk = Ts if K == 2 else np.array([1000, 10000, 100000])
            pts = [(T, W[(K, T, a)]) for T in Tk if (K, T, a) in W]
            if not pts:
                continue
            x = np.array([p[0] for p in pts]); y = np.array([p[1]["mm"] for p in pts]); s = np.array([p[1]["mm_se"] for p in pts])
            ax.errorbar(x, y, yerr=Z * s, fmt=MRK[a], ms=3, color=COL[a], ls=LS[a] if K == 2 else (0, (1, 1)),
                        lw=LW.get(a, 1.0) if K == 2 else 0.8, elinewidth=0.6, capsize=0,
                        mfc=COL[a] if K == 2 else "white")
    ax.set_xscale("log")
    ax.set_xlabel("horizon $T$")
    ax.set_ylabel(r"$\max_\Delta\ R_T/\sqrt{KT}$")
    ax.set_title(r"$K=2$ (filled), $K=10$ (open)")
    style(ax)
    h, l = axs[0].get_legend_handles_labels()
    ph, pl = ref_proxies(("log T", "any", "lead"))
    fig.legend(h + ph, l + pl, loc="outside lower center", ncol=5, frameon=False)
    save(fig, "fig_worst.pdf")


def checks(summary):
    """Exact computation (frozen indices, K = 2) against direct simulation at the gaps of the simulation grid."""
    for T in (1000, 10000, 100000):
        d = load(f"ts_K2_T{T}")
        if d is None:
            continue
        for a in FROZEN:
            m = load(f"mc_K2_T{T}_{a}")
            if m is None:
                continue
            ex = np.exp(np.interp(np.log(m["gaps"]), np.log(d["gaps"]), np.log(d[f"{a}|EN"])))
            exs = np.interp(np.log(m["gaps"]), np.log(d["gaps"]), d[f"{a}|EN_se"])
            z = (m["EN"] - ex) / np.sqrt(m["EN_se"] ** 2 + exs ** 2)
            rel = np.abs(m["EN"] - ex) / ex
            summary.append(f"check T={T:6d} {a:14s}: z-scores sim - exact: mean {z.mean():+.2f}, sd {z.std():.2f},"
                           f" max |z| {np.abs(z).max():.2f}; max relative difference {rel.max():.3f};"
                           f" se ratio sim/exact median {np.median(m['EN_se'] / np.maximum(exs, 1e-12)):.1f}")


def main():
    os.makedirs(FIG, exist_ok=True)
    summary = []
    fig_regret(summary)
    fig_profile(summary)
    W = worst_cases(summary)
    fig_worst(W)
    checks(summary)
    secs = 0.0
    for p in glob.glob(os.path.join(OUT, "*.npz")):
        secs += float(np.load(p)["seconds"])
    summary.append(f"total compute {secs:.0f} s (sum over jobs)")
    with open(os.path.join(OUT, "summary.txt"), "w") as f:
        f.write("\n".join(summary) + "\n")
    print("\n".join(summary))


if __name__ == "__main__":
    main()
