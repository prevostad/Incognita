"""First-order constants of the instance of Example ex:instance (P013, Section 7).

- 1/K_inf(nu_2, mu*) on [0,1] (empirical KL-UCB, and KL-UCB-Transfer here since mu'_2 + L > mu*):
  dual formula of Honda and Takemura (2010), K_inf(F, mu) = max_{0<=lam<=1/(1-mu)} E_F log(1 - lam (X - mu)),
  the expectation computed by a fine midpoint rule on the density of nu_2.
- 1/K^(2)_2 and D^(2)_2(c) for the rounded laws on {0,1/2,1} with d = TV, by the primal solver of
  P002 (p002_d8.py, a copy of P002's notebook/calculs/d8.py: J by multistart SLSQP, D by bisection).
Output: constants13.txt (this directory). Usage: python3 constants13.py
"""
import numpy as np
from p002_d8 import Dc, kinf

MU, L = 0.595, 0.11
Y = np.array([0.0, 0.5, 1.0])
NU2 = np.array([0.0335, 0.933, 0.0335])


def kinf_density():
    # nu_2 = 0.98 U[0.45,0.55] + 0.01 U[0,0.1] + 0.01 U[0.9,1]; midpoint rule with 10^5 points per piece
    xs, ws = [], []
    for w, a, b in [(0.98, 0.45, 0.55), (0.01, 0.0, 0.1), (0.01, 0.9, 1.0)]:
        n = 100000
        x = a + (np.arange(n) + 0.5) * (b - a) / n
        xs.append(x)
        ws.append(np.full(n, w / n))
    x, p = np.concatenate(xs), np.concatenate(ws)
    lam = np.linspace(0, 1 / (1 - MU), 20001)[:-1]
    best = 0.0
    for chunk in np.array_split(lam, 50):
        v = np.log1p(-np.outer(chunk, x - MU)) @ p
        best = max(best, v.max())
    return best


def main():
    lines = []
    k = kinf_density()
    lines.append("K_inf(nu_2, mu*) on [0,1] = %.4f, 1/K_inf = %.3f" % (k, 1 / k))
    k2, _ = kinf(NU2, Y, MU)
    lines.append("K^(2)_2 = %.4f, 1/K^(2)_2 = %.3f" % (k2, 1 / k2))
    for c in [0, 5, 10, 20, 25]:
        d = 1 / k2 if c == 0 else Dc(c, NU2, NU2, Y, MU, L, 'TV')
        lines.append("c = %2d: D^(2)_2(c) = %.4f" % (c, d))
    text = "\n".join(lines) + "\n"
    print(text)
    open("constants13.txt", "w").write(text)


if __name__ == "__main__":
    main()
