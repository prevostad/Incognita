"""Timing of the engines (not part of the results)."""
import time, sys, numpy as np
import banditlib as bl, twostacks as ts
T = 20000
for K, L in ((2, 20000), (10, 4000)):
    for alg in bl.ALGS:
        mus = np.zeros((L, K)); mus[:, 1:] = -0.1
        t0 = time.time(); bl.simulate(alg, mus, 2000, np.arange(L), 1, use_is=True); dt = time.time() - t0
        print(f"K={K} {alg:14s} {dt / (L * 2000) * 1e9:6.1f} ns per lane-round", flush=True)
xs = ts.x_grid(T); ns = ts.needed_ns(T, xs)
hist = np.zeros((3, len(ns), ts.NB), dtype=np.float32)
t0 = time.time(); ts.run_stacks(T, 2, list(bl.FROZEN), np.arange(4000), 1, ns, hist); dt = time.time() - t0
print(f"two-stack: {dt / (4000 * T) * 1e9:.1f} ns per stack-step (3 algorithms)", flush=True)
t0 = time.time(); ts.counts_from_hist(T, xs, ns, hist[0], 4000, ts.gap_grid(T, 2)); print(f"post-processing {time.time() - t0:.1f} s ({len(xs)} x)")
