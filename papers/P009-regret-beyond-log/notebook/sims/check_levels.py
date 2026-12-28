"""Levels compared in the attributions of P009, version 3 (defects SC1.1 and SC1.3 of the scope report of 2026-12-28).

(a) The boundary of [Lai87, Example 1, (2.29)], g(n/N) with g(1/u) = log u - (1/2) log log u - (1/2) log(16 pi), at a count
    n = c log N: it is log N - (3/2) log log N - log c - (1/2) log(16 pi) + o(1).
(b) The levels of four crossing bounds uniform in the gap, written as the l in the radius sqrt(2 l / s), against y = n/s
    (y = T/(kappa_M K s) for lem:blocks, 1/(s delta) for [LS, Lemma 9.3], alpha/s for [L18, Lemma 12(a)]).

Run: python3 check_levels.py   (output: ../out/check_levels.txt)
"""
from math import e, log, pi

print("(a) g(n/N) - (log N - 1.5 log log N) at n = c log N, and its limit")
for log_n_big in (1e2, 1e4, 1e8, 1e12):
    for c in (1.0, 5.0):
        u = log_n_big - log(c * log_n_big)  # log(N/n)
        g = u - 0.5 * log(u) - 0.5 * log(16 * pi)
        limit = -log(c) - 0.5 * log(16 * pi)
        print("log N = %8.0e  c = %g  difference = %8.4f  limit = %8.4f"
              % (log_n_big, c, g - (log_n_big - 1.5 * log(log_n_big)), limit))

print()
print("(b) levels; 'none' = the count is outside the range of the bound")
print("%8s %14s %14s %10s %10s %10s" % ("y", "blocks c_M=1/2", "blocks c_M=0", "RZ24 L11", "L18 L12a", "LS L9.3"))
for y in (1e9, 1e6, 1e3, 10.0, e, 1.0, 0.1, 0.001):
    ours = log(1 + y)
    rz = "%10.3f" % log(max(y, e)) if y >= 1 else "      none"
    l18 = log(y + e) + 0.5 * log(log(y + e))
    ls = 2 * log(max(1.0, y))
    print("%8.3g %14.3f %14.3f %s %10.3f %10.3f" % (y, 0.5 + ours, ours, rz, l18, ls))
