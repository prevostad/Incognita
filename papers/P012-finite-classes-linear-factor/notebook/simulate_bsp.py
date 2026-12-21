"""Simulations of the learner BSP(eps) of P012 (Algorithm alg:bsp, Definition def:bsp).

Instances (Bernoulli rewards, K = 5 arms):
  unimodal: path graph 1-2-3-4-5, means (0.05, 0.10, 0.95, 0.10, 0.05); class Theta_U of the path
            (Section "Unimodal bandits", cor:unimodal);
  linear:   features phi_b = (1, z_b), z = (0, 0.03, 0.06, 0.09, 1), parameter w = (0.05, 0.9), means
            (0.05, 0.077, 0.104, 0.131, 0.95); class Theta_lin on the maximal domain
            {w : w0 + w1 z_b in (0,1) for every b} (cor:linear(iii): every instance is regular).
            The z are not equispaced so that the gap of the best arm (0.819) is large: condition (C3)
            of def:bsp, rho_l = (log t_l)^(-1/4) < gap/2, needs log t_l > (2/gap)^4, i.e. 35.6 here
            (6243 with equispaced z and the same range of means).
Grids: t_l = ceil(4^(x^(l-1))), l >= 1, made strictly increasing, the ends < K dropped (def:grid asks
  t_1 >= K; 4^(x^0) = 4 < K), kept while t_l <= 1e18; x in {1.5, 2, 3}.

Learners (all batched: they use the rewards up to the last batch end only):
  BSP(eps): Algorithm alg:bsp, eps in {0.1, 0.5}, exactly as in def:bsp. The GLR statistic Z_l and the
            allocation eta_l are computed over the closure of the class (same infimum, by continuity):
            * unimodal, Z_l: for each candidate peak p != leader, the minimum of sum_b N_b kl(m_b, l_b)
              over the mean vectors l unimodal with mode p (non-decreasing up to p, non-increasing
              after p); kl(m, .) is a Bregman divergence, so the minimiser is the weighted-L2
              unimodal fit: a block [j, k] containing p pooled at its count-weighted mean v, and the
              pool-adjacent-violators fits of the two remaining chains (which must stay <= v); the
              minimum is taken exactly over the (j, k) (checked against SLSQP on random inputs);
            * linear, Z_l: means are affine in (u, v) = (mean at z = 0, mean at z = 1), (u, v) in
              [0,1]^2; the alternatives to an extreme leader form a half-plane (v <= u if z_c = 1), to
              an interior leader the whole square; the convex objective is minimised on the square
              (L-BFGS-B) and, if the minimiser is not an alternative, on the line u = v, where the
              minimiser is the count-weighted mean of the empirical means;
            * eta_l (only when certified): F_sigma is minimised on F_l by cutting planes: the outer
              problem (finitely many linear cuts, variables zeta_b = eta_b Delta_b) is solved by SLSQP;
              the oracle g(eta) = inf over the closure of Alt_l of sum_b eta_b kl(m_b, l_b) is exact:
              when certified every m_b (b != c) is below lo := m_c - rho_l, so the cheapest
              alternatives put the leader at lo; unimodal: every arm between c and the new peak p is
              set to lo, the two other chains are weighted PAVA fits (weights eta); linear with c at
              an end of the segment: l_b = lo for every b; the procedure stops when g >= 1 - 1e-7 and
              eta is rescaled by 1/g (g is 1-homogeneous).
  HY:       HY of P000 (its Definition def:hy) with its default parameters (w0 = 1, beta = 2,
            omega^dy, theta_l = 1/log log t_l, gamma_l = min(1/2, (log t_l)^(-1/4))), transcribed from
            P000's notebook/experiments.py (class HY), for Bernoulli laws (K_inf(Ber(p), mu) = kl(p, mu)).
            HY ignores the class.
  IMED:     IMED of Honda and Takemura (2015, Algorithm 1) with the statistics frozen at the last batch
            end and the current counts: pull argmin N_c K_inf(F_c, m*) + log N_c, the leader on ties
            (as in P012's notebook/simulate.py and P000's IMEDFrozen).
  TS:       Thompson sampling of Kalkanli and Ozgur (2021, Algorithm 1), the Gaussian version of
            simulate.py: prior N(0,1), posterior N(S_c/(1+N_c), 1/(1+N_c)), frozen at the batch end,
            one sample per arm and round; the counts of a batch are Multinomial(B, q), q_c the
            probability that the sample of c is the largest (a 1-d integral, computed in log scale).
  OSUB (Combes and Proutiere 2014, Section 4.2) is not simulated: a faithful batched version (KL-UCB
            index on the neighbourhood of the leader with the counter l_{L(n)}(n) of rounds as leader,
            whose printed form l_k(L(n)) is a misprint, see literature/notes/CP14.md) was not
            implemented and checked in the time available.

Exact batch-by-batch simulation. Within a batch the choices of these deterministic learners (BSP, HY,
IMED) do not depend on the rewards of the batch: the counts at the end of the batch are computed
event by event (paced phases: the targets are non-decreasing step functions of t, filled in bulk when
they are constant; IMED phases: the leader is pulled in bulk until another index drops below its
own), without looping over rounds; both engines agree exactly with a round-by-round simulation on
random small batches. The reward sums of the batch are then Binomial (normal approximation above
2^62 pulls, only in the supplementary runs). Regret: pseudo-regret sum_b Delta_b N_b(t_l), whose mean
over the runs estimates R(t_l). At very large t (supplementary runs), the IMED engine resolves the
round where an index crosses the leader's up to a relative error 1e-12, below the float resolution.

Main experiment (as asked): 200 runs per (instance, x, learner), t_l <= 1e18.
Supplementary experiment: the same grids continued up to t_l <= e^700 (200 runs; BSP, HY, IMED; TS is
excluded, its multinomial batch counts need more than 2^63 rounds), because at t_l <= 1e18 no batch of
BSP is governed by a certified leader on these grids (C3 needs log t_l > 30.6 (unimodal) or 35.6
(linear) and the next end is then beyond 1e18).

Run (from the paper directory): python3 notebook/simulate_bsp.py   (about 2.5 minutes, one core;
writes results_bsp.csv, fig_bsp_unimodal.pdf, fig_bsp_linear.pdf, fig_bsp_extended_unimodal.pdf,
fig_bsp_extended_linear.pdf next to this script). Dependencies: numpy, scipy, matplotlib; fixed seed.
"""
import csv
import math
import os
import time

import numpy as np
from scipy.optimize import linprog, minimize, minimize_scalar
from scipy.special import log_ndtr

HERE = os.path.dirname(os.path.abspath(__file__))
TMAX = 10**18
RUNS = 200
TMAX_EXT = int(math.exp(700.0))      # supplementary horizon (beyond the referee's 1e18)
RUNS_EXT = 200
SEED = 20261221
XS = (1.5, 2.0, 3.0)
EPSS = (0.1, 0.5)
K = 5
UNI_MEANS = (0.05, 0.10, 0.95, 0.10, 0.05)
LIN_Z = (0.0, 0.03, 0.06, 0.09, 1.0)
LIN_W = (0.05, 0.90)
LIN_MEANS = tuple(LIN_W[0] + LIN_W[1] * z for z in LIN_Z)
INF = math.inf


# ----------------------------------------------------------------------------- basics
def kl(p, q):
    """Bernoulli divergence kl(p, q), p in [0,1], q in [0,1]."""
    if q <= 0.0:
        return 0.0 if p <= 0.0 else INF
    if q >= 1.0:
        return 0.0 if p >= 1.0 else INF
    d = q - p
    if 0.0 < p < 1.0 and abs(d) < 1e-5 * min(p, 1.0 - p):   # Taylor, avoids cancellation
        return d * d / (2 * p * (1 - p)) + d ** 3 * (1 / (1 - p) ** 2 - 1 / p ** 2) / 3
    r = 0.0
    if p > 0.0:
        r += p * math.log(p / q)
    if p < 1.0:
        r += (1.0 - p) * math.log((1.0 - p) / (1.0 - q))
    return max(r, 0.0)


def kinf_ber(p, mu):
    """K_inf(Ber(p), mu) over the laws on [0,1] (def:kinf): kl(p, mu) if p < mu, else 0."""
    return 0.0 if p >= mu else kl(p, mu)


def grid(x, tmax=TMAX):
    ends, l = [], 1
    while True:
        e = x ** (l - 1)
        if e * math.log(4.0) > math.log(tmax) + 1:
            return ends
        t = math.ceil(4.0 ** e)
        l += 1
        if t > tmax:
            return ends
        if t < K:
            continue
        if ends and t <= ends[-1]:
            t = ends[-1] + 1
        ends.append(t)


def binom(rng, n, p):
    if n <= 0:
        return 0
    if n < 2**62:
        return int(rng.binomial(n, p))
    k = int(round(n * p + math.sqrt(n * p * (1 - p)) * rng.standard_normal()))
    return min(max(k, 0), n)


def round_robin(t1):
    return [t1 // K + (1 if b < t1 % K else 0) for b in range(K)]


# ----------------------------------------------------------------------------- event engines
# A target spec is (base, U, terms): target(t) = base + U if terms is None, else
# base + min(U, max_k ceil(c_k (log t)^p_k)); it is non-decreasing in t.
def tgt_val(spec, L):
    base, U, terms = spec
    if terms is None:
        return base + U
    v = 0
    for c, p in terms:
        if c > 0:
            v = max(v, math.ceil(c * L ** p))
    return base + min(U, v)


def tgt_next(spec, n, t):
    """Smallest t' >= t with target(t') > n (None if never, or beyond float range)."""
    base, U, terms = spec
    nn = n - base
    if nn >= U:
        return None
    if nn < 0 or terms is None:
        return t
    best = None
    for c, p in terms:
        if c <= 0:
            continue
        Lthr = (nn / c) ** (1.0 / p)          # c L^p > nn  <=>  L > Lthr
        if Lthr > 700:
            continue
        tt = max(t, math.floor(math.exp(Lthr)) + 1)
        while math.ceil(c * math.log(tt) ** p) <= nn:    # float rounding of exp at large t
            tt += max(1, tt >> 40)
        best = tt if best is None else min(best, tt)
    return best


def paced(N, t, t1, order, specs, default):
    """Rounds t..t1: pull the first b of `order` with N_b(t-1) < target_b(t), else `default`."""
    while t <= t1:
        L = math.log(t)
        cur = {b: tgt_val(specs[b], L) for b in order}
        defs = [(b, cur[b] - N[b]) for b in order if N[b] < cur[b]]
        if defs:
            D = sum(d for _, d in defs)
            te = min(t + D - 1, t1)
            Le = math.log(te)
            if all(tgt_val(specs[b], Le) == cur[b] for b in order):
                r = te - t + 1                    # targets constant on [t, te]: fill in order
                for b, d in defs:
                    m = min(d, r)
                    N[b] += m
                    r -= m
                    if r == 0:
                        break
                t = te + 1
            else:
                N[defs[0][0]] += 1
                t += 1
        else:
            nx = [tgt_next(specs[b], N[b], t) for b in order]
            nx = [v for v in nx if v is not None]
            tn = min(nx) if nx else t1 + 1
            if tn <= t:
                tn = t + 1
            stop = min(t1, tn - 1)
            N[default] += stop - t + 1
            t = stop + 1


def imed_phase(N, t, t1, Kd, y, leader):
    """Rounds t..t1 of IMED with frozen divergences Kd (Kd[leader] = 0) and log weight y:
    pull argmin_c N_c Kd_c + y log N_c, the leader on ties (other ties: smallest index)."""
    assert Kd[leader] == 0.0
    r = t1 - t + 1

    def D(b, n, nl):
        """J_b(n) - J_leader(nl), computed with the ratio n/nl (no loss of precision at large nl)."""
        return (INF if Kd[b] == INF else n * Kd[b]) + y * math.log(n / nl)

    while r > 0:
        nl = N[leader]
        Ds = [0.0 if b == leader else D(b, N[b], nl) for b in range(K)]
        dmin = min(Ds)
        c = leader if dmin >= 0.0 else Ds.index(dmin)
        D2 = min(Ds[b] for b in range(K) if b != c)
        if c == leader:
            # pulled while y log(n/nl) <= D2, i.e. n <= nl e^(D2/y)
            if D2 == INF or D2 / y > 700:
                m = r
            else:
                m = int(math.floor(nl * math.expm1(D2 / y))) + 1
                # below float resolution of log(n/nl) (D2 ~ 1e-16): advance by nl/2^40 rounds,
                # a relative error < 1e-12 on the round where the next arm is pulled
                m = max(m, nl >> 40)
        else:
            # pulled while D_c(n) < D2 (D2 = 0 if the runner-up is the leader)
            lo, hi = N[c], N[c] + r - 1
            if Kd[c] > 0:
                hi = max(lo, min(hi, int((D2 - y * math.log(N[c] / nl)) / Kd[c]) + 1))
            if D(c, lo, nl) >= D2:
                m = 1
            else:
                while lo < hi:                      # largest n with D_c(n) < D2
                    mid = (lo + hi + 1) // 2
                    if D(c, mid, nl) < D2:
                        lo = mid
                    else:
                        hi = mid - 1
                m = lo - N[c] + 1
        m = max(1, min(m, r))
        N[c] += m
        r -= m


# ----------------------------------------------------------------------------- classes
def pava(y, w):
    """Weighted L2 non-decreasing isotonic fit (= the fit for any Bregman divergence)."""
    blocks = []
    for yi, wi in zip(y, w):
        blocks.append([wi * yi, wi, 1])
        while len(blocks) > 1 and blocks[-2][0] / blocks[-2][1] > blocks[-1][0] / blocks[-1][1]:
            s, ww, n = blocks.pop()
            blocks[-1][0] += s
            blocks[-1][1] += ww
            blocks[-1][2] += n
    out = []
    for s, ww, n in blocks:
        out += [s / ww] * n
    return out


def inc_fit(m, w):
    return pava(m, w) if len(m) else []


def dec_fit(m, w):
    return pava(m[::-1], w[::-1])[::-1] if len(m) else []


class Unimodal:
    name = "unimodal"

    def __init__(self, means):
        self.means = means
        a = max(range(K), key=lambda b: means[b])
        self.a, self.ms = a, means[a]
        nb = [b for b in (a - 1, a + 1) if 0 <= b < K]
        self.C = sum((self.ms - means[b]) / kl(means[b], self.ms) for b in nb)   # cor:unimodal
        self.check()

    def check(self):
        m, a = self.means, self.a
        assert all(m[b] < m[b + 1] for b in range(a)) and all(m[b] > m[b + 1] for b in range(a, K - 1))

    def peak_cost(self, m, w, p):
        """min of sum_b w_b kl(m_b, l_b) over l unimodal with mode p (closure)."""
        # The minimiser is the weighted-L2 unimodal fit (Bregman divergence): a block [j, k] that
        # contains p, pooled at its weighted mean v, and the isotonic fits of the two remaining
        # chains, which must stay <= v. Every feasible candidate is admissible; the optimum is one
        # of them: exact minimum over the (j, k) (at most 9 candidates for K = 5).
        w = [float(wi) for wi in w]
        best = INF
        for j in range(p + 1):
            left = inc_fit(m[:j], w[:j])
            for k in range(p, K):
                right = dec_fit(m[k + 1:], w[k + 1:])
                wb = sum(w[j:k + 1])
                v = sum(w[i] * m[i] for i in range(j, k + 1)) / wb
                if any(f > v + 1e-15 for f in left) or any(f > v + 1e-15 for f in right):
                    continue
                lam = left + [v] * (k + 1 - j) + right
                best = min(best, sum(w[i] * kl(m[i], lam[i]) for i in range(K)))
        return best

    def glr(self, m, N, c):
        return min(self.peak_cost(m, N, p) for p in range(K) if p != c)

    def oracle(self, m, eta, c, lo):
        """inf over the closure of Alt_l of sum_{b != c} eta_b kl(m_b, l_b); all m_b < lo (b != c)."""
        w = [e + 1e-12 for e in eta]
        best = None
        for p in range(K):
            if p == c:
                continue
            lam = [0.0] * K
            lam[c] = lo
            if p > c:
                for b in range(c + 1, p + 1):
                    lam[b] = lo
                lam[:c] = inc_fit(m[:c], w[:c])
                lam[p + 1:] = dec_fit(m[p + 1:], w[p + 1:])
            else:
                for b in range(p, c):
                    lam[b] = lo
                lam[:p] = inc_fit(m[:p], w[:p])
                lam[c + 1:] = dec_fit(m[c + 1:], w[c + 1:])
            val = sum(eta[b] * kl(m[b], lam[b]) for b in range(K) if b != c)
            if best is None or val < best[0]:
                best = (val, lam)
        return best


class Linear:
    name = "linear"

    def __init__(self, z, w):
        self.z = z
        self.means = tuple(w[0] + w[1] * zz for zz in z)
        assert min(z) == 0.0 and max(z) == 1.0 and len(set(z)) == K
        a = max(range(K), key=lambda b: self.means[b])
        self.a, self.ms = a, self.means[a]
        self.C, self.C_closed = self.structured_constant()

    def mu(self, u, v):
        return [(1 - zz) * u + zz * v for zz in self.z]

    def structured_constant(self):
        """LP of def:gl. a = the arm with z = 1. Alt(theta) = {(u, v): v = m*, u in (m*, 1)}
        (mean m* at z = 1, slope < 0); the LP is solved by linprog on a grid of 2000 values of u
        (one constraint per value), and compared with its closed form min_b Delta_b/kl(m_b, m*)
        (the constraints are increasing in u, so the binding one is u -> m*)."""
        m, ms, a = self.means, self.ms, self.a
        assert self.z[a] == 1.0
        us = ms + (1 - ms) * np.linspace(1e-9, 1 - 1e-9, 2000)
        A = np.array([[kl(m[b], lam_b) for b, lam_b in enumerate(self.mu(u, ms))] for u in us])
        cost = np.array([ms - m[b] for b in range(K)])
        res = linprog(cost, A_ub=-A, b_ub=-np.ones(len(us)), bounds=[(0, None)] * K, method="highs")
        closed = min((ms - m[b]) / kl(m[b], ms) for b in range(K) if b != a)
        assert abs(res.fun - closed) < 1e-6 * closed, (res.fun, closed)
        return res.fun, closed

    def _fit(self, m, w):
        tot = sum(w)
        wn = [wi / tot for wi in w]

        def f(x):
            return sum(wn[b] * kl(m[b], q) for b, q in enumerate(self.mu(x[0], x[1])))

        x0 = [min(max(m[0], 0.01), 0.99), min(max(m[-1], 0.01), 0.99)]
        res = minimize(f, x0, method="L-BFGS-B", bounds=[(1e-12, 1 - 1e-12)] * 2)
        return res.x, tot * res.fun, tot

    def glr(self, m, N, c):
        (u, v), val, tot = self._fit(m, N)
        mbar = sum(N[b] * m[b] for b in range(K)) / tot
        line = sum(N[b] * kl(m[b], mbar) for b in range(K))    # u = v: all means tie
        if self.z[c] == 1.0:
            return val if v <= u else line
        if self.z[c] == 0.0:
            return val if u <= v else line
        return min(val, line)                                     # interior leader: no constraint

    def oracle(self, m, eta, c, lo):
        hi = 2 * m[c] - lo
        if self.z[c] in (0.0, 1.0):
            lam = [lo] * K                 # all m_b < lo <= mean of every arm: u = v = lo is optimal
            return sum(eta[b] * kl(m[b], lo) for b in range(K) if b != c), lam
        zc = self.z[c]                     # interior leader (never certified in these runs)

        def f(x):
            return sum(eta[b] * kl(m[b], q) for b, q in enumerate(self.mu(x[0], x[1])) if b != c)

        cons = [{"type": "ineq", "fun": lambda x: (1 - zc) * x[0] + zc * x[1] - lo},
                {"type": "ineq", "fun": lambda x: hi - (1 - zc) * x[0] - zc * x[1]}]
        res = minimize(f, [lo, lo], method="SLSQP", bounds=[(1e-9, 1 - 1e-9)] * 2, constraints=cons)
        return res.fun, self.mu(*res.x)


def allocation(cls, m, c, lo, sigma):
    """Unique minimiser of F_sigma(eta; m, c) on F_l (def:bsp), by cutting planes."""
    others = [b for b in range(K) if b != c]
    gap = np.array([m[c] - m[b] for b in others])
    cuts = []
    eta = [0.0 if b == c else 1.0 for b in range(K)]
    for _ in range(60):
        g, lam = cls.oracle(m, eta, c, lo)
        if g >= 1 - 1e-7 and cuts:
            break
        cuts.append([kl(m[b], lam[b]) for b in others])
        A = np.array(cuts) / gap[None, :]            # constraints in zeta = eta * gap
        z0 = np.full(len(others), 1.0 / max(A.max(), 1e-300) * 2)
        res = minimize(lambda z: np.sum(z ** (1 + sigma)), z0,
                       jac=lambda z: (1 + sigma) * z ** sigma,
                       constraints=[{"type": "ineq", "fun": lambda z: A @ z - 1.0, "jac": lambda z: A}],
                       bounds=[(0, None)] * len(others), method="SLSQP",
                       options={"ftol": 1e-12, "maxiter": 500})
        zeta = np.maximum(res.x, 0.0)
        eta = [0.0] * K
        for i, b in enumerate(others):
            eta[b] = zeta[i] / gap[i]
    g, _ = cls.oracle(m, eta, c, lo)
    return [e / g for e in eta]


# ----------------------------------------------------------------------------- learners
def run_bsp(cls, ends, rng, eps):
    means = cls.means
    sigma = math.log(1 + eps / 10) / math.log(K)
    N = round_robin(ends[0])
    S = [binom(rng, N[b], means[b]) for b in range(K)]
    U = 1                      # U_l
    x_prev = 1.0               # x_{l-1}
    out, cert = [], []
    for l in range(1, len(ends) + 1):
        tl = ends[l - 1]
        out.append(sum((cls.ms - means[b]) * N[b] for b in range(K)))
        L = math.log(tl)
        x_l = 1.0 if l == 1 else L / math.log(ends[l - 2])
        U_next = math.ceil(L ** 2)
        W = [b for b in range(K) if N[b] >= 0.5 * U]
        mh = [S[b] / N[b] for b in range(K)]
        pool = W if W else list(range(K))
        c = max(pool, key=lambda b: (mh[b], -b))
        thr = (1 + eps / 4) * x_prev ** 2 * L
        rho = L ** (-0.25)
        c2 = all(0 < v < 1 for v in mh) and all(mh[b] < mh[c] for b in range(K) if b != c)
        c3 = c2 and rho < 0.5 * min(mh[c] - mh[b] for b in range(K) if b != c)
        certified = False
        if c2 and c3:
            Z = cls.glr(mh, N, c)
            certified = Z >= thr
        cert.append(certified)
        if l == len(ends):
            break
        if certified:
            eta = allocation(cls, mh, c, mh[c] - rho, sigma)
            coef = (1 + 0.75 * eps) * x_l ** 2
            specs = {b: (K, U_next, [(1.0, 0.75), (coef * eta[b], 1.0)]) for b in range(K) if b != c}
            order = [b for b in range(K) if b != c]
        else:
            specs = {b: (K, U_next, None) for b in range(K)}
            order = list(range(K))
        N0 = list(N)
        paced(N, tl + 1, ends[l], order, specs, c)
        for b in range(K):
            S[b] += binom(rng, N[b] - N0[b], means[b])
        U, x_prev = U_next, x_l
    return out, cert


def run_hy(cls, ends, rng, w0=1.0, beta=2.0):
    means = cls.means
    N = round_robin(ends[0])
    S = [binom(rng, N[b], means[b]) for b in range(K)]
    y_prev, U = 1.0, 1
    prev_leader, prev_Kh = None, None
    out = []
    for l in range(1, len(ends) + 1):
        tl = ends[l - 1]
        out.append(sum((cls.ms - means[b]) * N[b] for b in range(K)))
        if l == len(ends):
            break
        L = math.log(tl)
        x = 1.0 if l == 1 else L / math.log(ends[l - 2])
        y = x * x
        U_next = math.ceil(L ** beta)
        theta = 1.0 / math.log(L) if tl >= math.e ** math.e else 1.0
        log_s = (1 + theta) * L
        s = math.floor(math.exp(log_s)) if log_s < 700 else None
        omega = 2.0 ** (-math.floor(0.25 * math.log2(max(L, 1.0))))
        gamma = min(0.5, max(L, 1.0) ** (-0.25))
        mt = [S[b] / (N[b] + w0) for b in range(K)]
        leader = max(range(K), key=lambda b: (mt[b], -b))
        Kt = [kinf_ber(mt[b], mt[leader]) for b in range(K)]
        W = [b for b in range(K) if N[b] >= 0.5 * U]
        ref = max(W, key=lambda b: (mt[b], -b)) if W else leader
        Kh = [kinf_ber(mt[b], mt[ref]) for b in range(K)]
        if l == 1:
            Lam = L
        else:
            vals = [N[b] * prev_Kh[b] / y_prev + math.log(N[b]) if prev_Kh[b] < INF else INF
                    for b in range(K) if b not in W and b != prev_leader]
            Lam = min([L] + vals)
        h = (1 - gamma) * y_prev * Lam
        rejected = [b != leader and Kh[b] > 0 and N[b] * Kh[b] >= h for b in range(K)]
        N0 = list(N)
        t1 = ends[l]
        imed_end = t1 if s is None else min(s, t1)
        imed_phase(N, tl + 1, imed_end, Kt, y, leader)
        if imed_end < t1:
            specs = {}
            for b in range(K):
                if b == leader:
                    continue
                if rejected[b]:
                    cc = 0.0 if Kh[b] == INF else (1 + omega) * y / Kh[b]
                    specs[b] = (K - 1, U_next, [(cc, 1.0)])
                else:
                    specs[b] = (K - 1, U_next, None)
            paced(N, imed_end + 1, t1, [b for b in range(K) if b != leader], specs, leader)
        for b in range(K):
            S[b] += binom(rng, N[b] - N0[b], means[b])
        prev_leader, prev_Kh, y_prev, U = leader, Kh, y, U_next
    return out


def run_imed(cls, ends, rng):
    means = cls.means
    N = round_robin(ends[0])
    S = [binom(rng, N[b], means[b]) for b in range(K)]
    out = []
    for l in range(1, len(ends) + 1):
        out.append(sum((cls.ms - means[b]) * N[b] for b in range(K)))
        if l == len(ends):
            break
        mh = [S[b] / N[b] for b in range(K)]
        leader = max(range(K), key=lambda b: (mh[b], -b))
        Kd = [kinf_ber(mh[b], mh[leader]) for b in range(K)]
        N0 = list(N)
        imed_phase(N, ends[l - 1] + 1, ends[l], Kd, 1.0, leader)
        for b in range(K):
            S[b] += binom(rng, N[b] - N0[b], means[b])
    return out


def ts_probs(mu, sd):
    """q_c = P(c has the largest of independent N(mu_b, sd_b^2) samples), in log scale."""
    logq = np.empty(K)
    for c in range(K):
        oth = [b for b in range(K) if b != c]
        mo, so = mu[oth], sd[oth]

        def f(z):
            z = np.atleast_1d(z)
            u = (mu[c] + sd[c] * z[:, None] - mo[None, :]) / so[None, :]
            return -0.5 * z ** 2 + log_ndtr(u).sum(axis=1)

        hi = max(0.0, float(np.max((mo - mu[c]) / sd[c]))) + 60.0
        zs = minimize_scalar(lambda z: -f(z)[0], bounds=(-60.0, hi), method="bounded",
                             options={"xatol": 1e-10}).x
        off = np.geomspace(1e-9, 40.0, 1500)
        z = np.concatenate([zs - off[::-1], [zs], zs + off])
        v = f(z)
        mx = v.max()
        logq[c] = mx + math.log(np.trapezoid(np.exp(v - mx), z)) - 0.5 * math.log(2 * math.pi)
    q = np.exp(logq - logq.max())
    return q / q.sum()


def run_ts(cls, ends, rng):
    means = cls.means
    N = round_robin(ends[0])
    S = [binom(rng, N[b], means[b]) for b in range(K)]
    out = []
    for l in range(1, len(ends) + 1):
        out.append(sum((cls.ms - means[b]) * N[b] for b in range(K)))
        if l == len(ends):
            break
        n = np.array(N, dtype=float)
        q = ts_probs(np.array(S, dtype=float) / (1 + n), 1 / np.sqrt(1 + n))
        B = ends[l] - ends[l - 1]
        k = rng.multinomial(B, q)
        for b in range(K):
            N[b] += int(k[b])
            S[b] += binom(rng, int(k[b]), means[b])
    return out


# ----------------------------------------------------------------------------- driver
def cp_constant(cls):
    return sum((cls.ms - m) / kinf_ber(m, cls.ms) for b, m in enumerate(cls.means) if b != cls.a)


def mean_se(arr):
    """Mean and standard error over the runs (axis 0), scaled to avoid overflow of the squares."""
    scale = max(float(np.abs(arr).max()), 1.0)
    a = arr / scale
    return a.mean(axis=0) * scale, a.std(axis=0, ddof=1) * scale / math.sqrt(arr.shape[0])


# learners: solid lines with markers; reference lines: black dashed (x^2 C) and dotted (x^2 C_P)
STYLES = {"BSP(0.1)": dict(color="#1f5fa8", ls="-", marker="o"),
          "BSP(0.5)": dict(color="#6fa8dc", ls="-", marker="o", mfc="white"),
          "HY": dict(color="#c2571a", ls="-", marker="s"),
          "IMED-frozen": dict(color="#3d8b3d", ls="-", marker="^"),
          "TS-batched": dict(color="#7b4ea3", ls="-", marker="v")}


def experiment(tag, classes, learners, tmax, runs, ss, rows, t0):
    results = {}
    for cls in classes:
        CP = cp_constant(cls)
        print(f"[{tag}, {cls.name}] means={tuple(round(v, 4) for v in cls.means)} "
              f"C={cls.C:.4f} C_P={CP:.4f}", flush=True)
        for x in XS:
            ends = grid(x, tmax)
            logs = [math.log(t) for t in ends]
            for name, fun in learners:
                rng = np.random.default_rng(ss.spawn(1)[0])
                certs = None
                if name.startswith("BSP"):
                    res = [fun(cls, ends, rng) for _ in range(runs)]
                    arr = np.array([r[0] for r in res], dtype=float)
                    certs = np.array([r[1] for r in res], dtype=float).mean(axis=0)
                else:
                    arr = np.array([fun(cls, ends, rng) for _ in range(runs)], dtype=float)
                mean, se = mean_se(arr)
                results[(cls.name, x, name)] = (np.array(logs), mean, se, certs)
                for i, t in enumerate(ends):
                    rows.append(dict(horizon=tag, instance=cls.name, x=x, learner=name, l=i + 1,
                                     t=t if t <= TMAX else f"{float(t):.4e}",
                                     log_t=f"{logs[i]:.4f}", regret_mean=f"{mean[i]:.6g}",
                                     regret_se=f"{se[i]:.4g}", ratio=f"{mean[i] / logs[i]:.6g}",
                                     ratio_se=f"{se[i] / logs[i]:.4g}",
                                     bsp_certified_frac="" if certs is None else f"{certs[i]:.3f}",
                                     x2_C=f"{x * x * cls.C:.6g}", x2_CP=f"{x * x * CP:.6g}",
                                     runs=runs))
                print(f"  x={x} {name:12s} last log t={logs[-1]:.2f}: R/log t = "
                      f"{mean[-1] / logs[-1]:.4g} +- {2 * se[-1] / logs[-1]:.2g}"
                      + ("" if certs is None else f"  certified fraction per end {np.round(certs, 2)}")
                      + f"   x^2C={x * x * cls.C:.3f} x^2C_P={x * x * CP:.3f}   [{time.time() - t0:.0f}s]",
                      flush=True)
    return results


def figure(plt, results, cls, learners, runs, fname, title_extra, mark_tmax=False, extra=None):
    """extra: optional (results, names) of another experiment, plotted too (TS of the main runs)."""
    CP = cp_constant(cls)
    fig, axes = plt.subplots(1, len(XS), figsize=(11, 3.8), sharey=True)
    series = [(results, name) for name, _ in learners]
    if extra is not None:
        series += [(extra[0], name) for name in extra[1]]
    for ax, x in zip(axes, XS):
        for res, name in series:
            lg, mean, se, _ = res[(cls.name, x, name)]
            st = STYLES[name]
            ax.plot(lg, mean / lg, ms=4, lw=1.2, label=name, **st)
            ax.fill_between(lg, np.maximum(mean - 2 * se, 1e-3) / lg, (mean + 2 * se) / lg,
                            color=st["color"], alpha=0.15, lw=0)
        ax.axhline(x * x * cls.C, color="k", ls="--", lw=1, label=r"$x^2 C(\theta)$")
        ax.axhline(x * x * CP, color="k", ls=":", lw=1, label=r"$x^2 C_{P}(\theta)$")
        if mark_tmax:
            ax.axvline(math.log(TMAX), color="grey", lw=0.8, ls="-.", label=r"$t=10^{18}$")
            ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_title(f"$x={x:g}$", fontsize=10)
        ax.set_xlabel(r"$\log t_\ell$")
        ax.grid(alpha=0.3, lw=0.5)
    axes[0].set_ylabel(r"$R(t_\ell)/\log t_\ell$ (mean $\pm 2$ s.e.)")
    handles, labels = axes[-1].get_legend_handles_labels()
    fig.legend(handles, labels, fontsize=8, loc="lower center", ncol=len(labels), frameon=False)
    fig.suptitle(f"{cls.name} instance, means {tuple(round(v, 3) for v in cls.means)}, {runs} runs"
                 + title_extra, fontsize=10)
    fig.tight_layout(rect=(0, 0.07, 1, 1))
    fig.savefig(os.path.join(HERE, fname))
    plt.close(fig)


def main():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    t0 = time.time()
    classes = [Unimodal(UNI_MEANS), Linear(LIN_Z, LIN_W)]
    learners = [("BSP(0.1)", lambda c, e, r: run_bsp(c, e, r, 0.1)),
                ("BSP(0.5)", lambda c, e, r: run_bsp(c, e, r, 0.5)),
                ("HY", run_hy), ("IMED-frozen", run_imed), ("TS-batched", run_ts)]
    rows = []
    ss = np.random.SeedSequence(SEED)
    res_main = experiment("main", classes, learners, TMAX, RUNS, ss, rows, t0)
    for cls in classes:
        figure(plt, res_main, cls, learners, RUNS, f"fig_bsp_{cls.name}.pdf", r", $t_\ell\leq 10^{18}$")
    # supplementary: the same grids continued up to t <= e^700 (TS excluded: its batch counts are
    # multinomial with more than 2^63 rounds); pseudo-regret with exact integer counts. The figures
    # of the paper show these runs, with TS from the main runs (ends t_l <= 1e18 only).
    ext = learners[:4]
    res = experiment("extended", classes, ext, TMAX_EXT, RUNS_EXT, ss, rows, t0)
    figure(plt, res, classes[0], ext, RUNS_EXT, "fig_bsp_extended_unimodal.pdf",
           r", grids continued to $t_\ell\leq e^{700}$ (TS: $t_\ell\leq10^{18}$)", mark_tmax=True,
           extra=(res_main, ["TS-batched"]))
    figure(plt, res, classes[1], ext, RUNS_EXT, "fig_bsp_extended_linear.pdf",
           r", grids continued to $t_\ell\leq e^{700}$ (TS: $t_\ell\leq10^{18}$)", mark_tmax=True,
           extra=(res_main, ["TS-batched"]))
    with open(os.path.join(HERE, "results_bsp.csv"), "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    print(f"done in {time.time() - t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
