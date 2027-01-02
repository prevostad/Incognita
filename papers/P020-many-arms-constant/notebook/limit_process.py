"""The limit K, n -> infinity of STC on given instances, simulated exactly: in phase j an arm of height M is
found with probability 1 - exp(-2 alpha_j (M - alpha_j)_+ u_j), and the phase lasts u_j (background 0)."""
import numpy as np


def limit_risk(M, d, M2, J, reps=200000, seed=0):
    rng = np.random.default_rng(seed)
    x = np.arange(1, J + 1) / J
    al = np.maximum(0.84, 0.56 / x)
    c = 0.69 * x**3
    u = np.diff(np.r_[0, c])
    b = 0.65 / x**3 - 0.27
    b[-1] = 0
    H = np.array([M] * d + [M2])
    B, stop = np.zeros(reps), np.full(reps, -1)
    for j in range(J):
        p = 1 - np.exp(-2 * al[j] * np.maximum(H - al[j], 0) * u[j])
        live = stop < 0
        new = (rng.random((reps, d + 1)) < p) & live[:, None]
        B = np.maximum(B, (new * H).max(1))
        stop[live & (B >= b[j])] = j
    cs = c[stop]
    return (H.max() * cs + (H.max() - B) * (1 - cs)).mean()


if __name__ == "__main__":
    for M in (0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.5, 8.0):
        print("M", M, "one arm: %.3f (J=60) %.3f (J=400)" % tuple(limit_risk(M, 0, M, J) for J in (60, 400)),
              " six and one: %.3f %.3f" % tuple(limit_risk(M, 6, M + 2.3, J) for J in (60, 400)))
