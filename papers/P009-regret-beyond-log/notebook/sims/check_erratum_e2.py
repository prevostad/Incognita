"""Checks behind erratum E2 (version 3 of P009): log log T on [10^3, 10^9], and the monotonicity in the gap of every
curve of Figure fig:profile, from the saved outputs ../out/*.npz (nothing is simulated).

    python3 check_erratum_e2.py        ->  prints, and writes ../out/check_erratum_e2.txt
"""
import math, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "out")
ALGS = ("MA-3", "UCB-R", "KL-UCB-switch", "MOSS", "TS", "IMED", "ADA-UCB")
FROZEN = ("MA-3", "KL-UCB-switch", "MOSS")


def load(name):
    p = os.path.join(OUT, name + ".npz")
    return dict(np.load(p)) if os.path.exists(p) else None


def falls(label, gaps, EN, se, lines):
    """One line per curve, and one per pair of consecutive gaps where the normalised count decreases."""
    o = np.argsort(gaps)
    g = gaps[o]
    y, s = g ** 2 / 2 * (EN[o] - 1), g ** 2 / 2 * se[o]
    bad = [i for i in range(len(g) - 1) if y[i + 1] < y[i]]
    lines.append(f"{label}: {len(g)} gaps from {g[0]:.4f} to {g[-1]:.4f}, {len(bad)} decrease(s)")
    for i in bad:
        lines.append(f"    gap {g[i]:.5f} -> {g[i + 1]:.5f}: {y[i]:.4f} -> {y[i + 1]:.4f}"
                     f" (standard errors {s[i]:.4f}, {s[i + 1]:.4f})")
    return len(bad)


def main():
    lines = [f"log log T: {math.log(math.log(T)):.4f} at T = {T:.0e}" for T in (1e3, 1e5, 1e9)]
    lines.append(f"log log T = 2 at T = {math.exp(math.exp(2)):.1f}; = 3 at T = {math.exp(math.exp(3)):.4e}")
    n = bad = 0
    for K in (2, 10):
        for T in (1000, 10000, 100000):
            d = load(f"ts_K2_T{T}") if K == 2 else None
            if d is not None:
                for a in FROZEN:
                    bad += falls(f"K={K} T={T} {a} [exact, line]", d["gaps"], d[f"{a}|EN"], d[f"{a}|EN_se"], lines)
                    n += 1
            for a in ALGS:
                m = load(f"mc_K{K}_T{T}_{a}")
                if m is None:
                    lines.append(f"K={K} T={T} {a} [simulation]: no file")
                    continue
                kind = "simulation, open markers" if K == 2 and a in FROZEN else "simulation"
                bad += falls(f"K={K} T={T} {a} [{kind}]", m["gaps"], m["EN"], m["EN_se"], lines)
                n += 1
    lines.append(f"total: {n} curves, {bad} decrease(s) between consecutive gaps")
    with open(os.path.join(OUT, "check_erratum_e2.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
