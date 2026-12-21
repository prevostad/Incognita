"""TV between the K_inf projection Q*_2 and nu_2 for the instance of ex:instance (P013).

Q*_2 has density 1/(1 - lam*(x - mu*)) with respect to nu_2 plus a mass at 1 (the maximiser of the
dual formula of Honda--Takemura 2010, Theorem 8); by prop:gain, total variation with L_2 = 0.11
improves on KL-UCB for every c > 0 iff TV(Q*_2, nu_2) > 0.11 (no drift: nu'_2 = nu_2).
Run: python3 projection13.py
"""
import numpy as np
from scipy.optimize import minimize_scalar

N = 200000
MU = 0.595


def cells(a, b, weight):
    x = a + (b - a) * (np.arange(N) + 0.5) / N
    return x, np.full(N, weight / N)


parts = [cells(0.45, 0.55, 0.98), cells(0.0, 0.1, 0.01), cells(0.9, 1.0, 0.01)]
x = np.concatenate([p[0] for p in parts])
w = np.concatenate([p[1] for p in parts])


def neg_dual(lam):
    return -np.sum(w * np.log(1 - lam * (x - MU)))


res = minimize_scalar(neg_dual, bounds=(0.0, 1 / (1 - MU) - 1e-12), method="bounded",
                      options={"xatol": 1e-13})
lam = res.x
g = 1 / (1 - lam * (x - MU))
mass1 = 1 - np.sum(w * g)
print("lambda* =", lam)
print("Kinf =", -res.fun, " 1/Kinf =", -1 / res.fun)
print("mass of Q* at 1 =", mass1, " mean of Q* =", np.sum(w * g * x) + mass1)
print("TV(Q*, nu_2) =", np.sum(w * np.clip(g - 1, 0, None)) + mass1)
print("mean gap mu* - mu_2 =", MU - np.sum(w * x))
