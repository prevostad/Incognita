"""P015: numerical checks of the constants (Gaussian rewards, variance 1).

1. The variational formula of the lower bound: for the pair (rho, xi),
   A = kl(mu_a, mu*) + beta kl(mu_a, xi), B = kl(rho, mu*) + beta kl(rho, xi);
   min_{rho, xi} A + (x-1) B = kl(mu_a, mu*) x (1+beta)/(x+beta).
2. min_{rho, xi} n' A + m B = kl(mu_a, mu*) (1+beta) n' n / (n + beta n'), n = n' + m.
3. The recursion z -> min(x z, F(z)) converges to z* = (1+beta)/((1+omega) x^2 (x+beta)).
4. Bernoulli: the supremum over pairs of x^3 kl/(A+(x-1)B) is > x^2.
"""
import numpy as np
from scipy.optimize import minimize


def gauss(p, q):
    return 0.5 * (p - q) ** 2


def bern(p, q):
    return p * np.log(p / q) + (1 - p) * np.log((1 - p) / (1 - q))


def value(kl, ma, ms, beta, n1, m):
    best = np.inf
    for r0 in (0.2, 0.5, 0.8):
        for z0 in (0.1, 0.3, 0.6):
            f = lambda u: (n1 * (kl(ma, ms) + beta * kl(ma, ma + u[1] * (ms - ma)))
                           + m * (kl(ma + u[0] * (ms - ma), ms)
                                  + beta * kl(ma + u[0] * (ms - ma), ma + u[1] * (ms - ma))))
            r = minimize(f, [r0, z0], bounds=[(1e-6, 1 - 1e-6)] * 2)
            best = min(best, r.fun)
    return best


print("1-2. Gaussian: numerical minimum against the closed form")
for x, beta in [(1.2, 1.5), (1.5, 2.0), (2.0, 2.5), (2.0, 10.0), (3.0, 4.0)]:
    d = gauss(0.3, 0.8)
    v1 = value(gauss, 0.3, 0.8, beta, 1.0, x - 1)
    print(x, beta, v1, d * x * (1 + beta) / (x + beta))
for n1, m, beta in [(3.0, 5.0, 2.0), (1.0, 7.0, 3.0)]:
    n = n1 + m
    print(n1, m, beta, value(gauss, 0.3, 0.8, beta, n1, m), d * (1 + beta) * n1 * n / (n + beta * n1))

print("3. recursion")
for x, beta, om in [(1.5, 2.0, 0.1), (2.0, 2.5, 0.2)]:
    z = 0.01
    for _ in range(200):
        z = min(x * z, ((1 + beta) / ((1 + om) * x ** 2) - x * z) / beta)
    print(x, beta, om, z, (1 + beta) / ((1 + om) * x ** 2 * (x + beta)))

print("4. Bernoulli: kl * constant, against x^2 and the Gaussian value x^2(x+beta)/(1+beta)")
for x, beta in [(1.5, 2.0), (2.0, 2.5), (2.0, 20.0)]:
    for ma, ms in [(0.3, 0.7), (0.5, 0.6), (0.25, 0.75)]:
        v = value(bern, ma, ms, beta, 1.0, x - 1)
        print(x, beta, ma, ms, x ** 3 * bern(ma, ms) / v, x ** 2, x ** 2 * (x + beta) / (1 + beta))


print("5. Bernoulli 0.3 / 0.6, x = 1.4: grid search of the supremum of Theorem lower(ii), x^2/kl, 1/kl")
r = np.linspace(0.3, 0.6, 3001)[:, None]
z = np.linspace(0.3, 0.6, 3001)[:-1][None, :]
for beta in (1.6, 2.8, 10.0):
    sup = (1.4 ** 3 / (bern(0.3, 0.6) + beta * bern(0.3, z)
                       + 0.4 * (bern(r, 0.6) + beta * bern(r, z)))).max()
    print(beta, sup, 1.4 ** 2 / bern(0.3, 0.6), 1 / bern(0.3, 0.6))
