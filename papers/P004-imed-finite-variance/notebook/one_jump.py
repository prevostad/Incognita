"""Cost of one negative jump for IMED (open question oq:boundary(b), report PF2.1 of pull request #632).

Arm 1: Bernoulli(m) rewards, except the s-th one, which is -y. Arm 2: the point mass at 0.
The run starts just after the jump, with N_1 = s and N_2 = 1, and stops when the empirical mean of
arm 1 is positive again. While that mean is <= 0, arm 2 is a leader with index log N_2, so arm 1 is
pulled exactly when N_2 >= exp(I_1), with I_1 = s K_inf(hat nu_1, 0) + log s (dual formula, solved in
closed form). Prints N_2 / (y/m) at the next pull of arm 1 after the jump, and at the end.
Usage: python one_jump.py runs seed
"""
import math
import sys

import numpy as np


def exp_index(ones, zeros, y):
    """exp(s K_inf(hat nu, 0) + log s) for `ones` rewards 1, `zeros` rewards 0 and one reward -y.

    The dual is max over 0 <= l <= 1 of ones*log(1-l) + log(1+l*y). It is concave and its derivative
    vanishes at l = (y-ones)/(y*(ones+1)), which is in [0, 1] when ones <= y."""
    s = ones + zeros + 1
    lam = (y - ones) / (y * (ones + 1))
    value = math.log1p(lam * y) + (ones * math.log1p(-lam) if ones else 0.0)
    return s * math.exp(value)


def cost(m, s, y, rng):
    ones = int(rng.binomial(s - 1, m))
    zeros = s - 1 - ones
    n2, first = 1, None
    while ones <= y:  # empirical mean of arm 1 at most 0
        n2 = max(n2, math.ceil(exp_index(ones, zeros, y)))
        if first is None:
            first = n2
        if rng.random() < m:
            ones += 1
        else:
            zeros += 1
    return first, n2


if __name__ == "__main__":
    runs, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = np.random.default_rng(seed)
    print(f"runs={runs} seed={seed}; 1/e={1/math.e:.3f}")
    print("   m      s  y/(sm)   first/(y/m)   final/(y/m)")
    for m in (0.4, 0.7):
        for s in (100, 1000):
            for ratio in (1.5, 3, 10, 30):
                y = ratio * s * m
                r = np.array([cost(m, s, y, rng) for _ in range(runs)], dtype=float) / (y / m)
                print(f"{m:4.1f} {s:6d} {ratio:7.1f} {r[:, 0].mean():13.3f} {r[:, 1].mean():13.3f}")
