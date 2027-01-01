"""Simulation of Trust-and-Compare (def:compare, thm:general-insurance) in two decision problems.

Usage: python3 insured.py > insured.txt      (about one minute, 4 processes)

Contextual bandit: K arms, finitely many contexts, a class of random functions. U is SquareCB with the
predictions of the exponential weights and gamma_t = sqrt(2 K t / log #G). B always pulls arm 0.
Episodic reinforcement learning: a tabular MDP with S states, A actions and H steps, returns in [0, 1].
U is an optimistic value iteration (Hoeffding bonuses, a new plan when a count has doubled). B plays the
optimal policy of a simulator, which is either the true MDP or a wrong one.
For each problem, c is chosen before the insured runs as the largest of log T and of twice the square of the
mean regret of U divided by n, over n <= T and over the two environments; so the hypothesis of the theorem is
checked numerically on these environments, and not proved.
"""
import math
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from multiprocessing import Pool
import numpy as np

SEED = 20270102


class Contextual:
    """Learner U for the contextual bandit: SquareCB."""
    def __init__(self, env, rng):
        self.env, self.rng = env, rng
        self.loss, self.t = np.zeros(len(env.g)), 0

    def decide(self):
        w = np.exp(-0.5 * (self.loss - self.loss.min()))
        pred = np.tensordot(w / w.sum(), self.env.g, axes=1)        # nx, K
        K = pred.shape[1]
        gamma = math.sqrt(2 * K * (self.t + 1) / math.log(len(self.env.g)))
        top = pred.argmax(1)
        p = 1 / (K + gamma * (pred.max(1, keepdims=True) - pred))
        r = np.arange(len(pred))
        p[r, top] = 0
        p[r, top] = 1 - p.sum(1)
        return (np.cumsum(p, 1) < self.rng.random((len(pred), 1))).sum(1).clip(0, K - 1)

    def learn(self, obs):
        x, a, y = obs
        self.loss += (self.env.g[:, x, a] - y) ** 2
        self.t += 1


class ContextualEnv:
    name = "contextual bandit"

    def __init__(self, truth):
        rng = np.random.default_rng(SEED + 1)
        m, nx, K = 64, 20, 4
        g = rng.uniform(0.1, 0.9, size=(m, nx, K))
        g[0, :, 0] = 0.7
        g[0, :, 1:] = rng.uniform(0.2, 0.5, size=(nx, K - 1))       # arm 0 best everywhere
        g[1, :, 0] = 0.2                                             # arm 0 bad everywhere
        g[1, :, 1:] = rng.uniform(0.3, 0.8, size=(nx, K - 1))
        self.g, self.mean, self.nx = g, g[truth], nx
        self.best = self.mean.max(1).mean()
        self.trusted = np.zeros(nx, dtype=int)

    def learner(self, rng):
        return Contextual(self, rng)

    def loss(self, d):
        return self.best - self.mean[np.arange(self.nx), d].mean()

    def play(self, d, rng):
        x = rng.integers(self.nx)
        y = float(rng.random() < self.mean[x, d[x]])
        return y, (x, d[x], y)


class Optimistic:
    """Learner U for the episodic problem."""
    def __init__(self, env, rng):
        self.env = env
        S, A = env.S, env.A
        self.n, self.nn = np.zeros((S, A)), np.zeros((S, A, S))
        self.r, self.last, self.plan = np.zeros((S, A)), np.zeros((S, A)), None

    def decide(self):
        if self.plan is None or (self.n >= 2 * np.maximum(self.last, 0.5)).any():
            e = self.env
            n = np.maximum(self.n, 1)
            P, r = self.nn / n[:, :, None], self.r / n
            bonus = np.where(self.n > 0, np.sqrt(0.5 * math.log(2 * e.S * e.A * e.H * n.sum()) / n), 1.0)
            V, pol = np.zeros(e.S), np.zeros((e.H, e.S), dtype=int)
            for h in range(e.H - 1, -1, -1):
                left = (e.H - h) / e.H                               # largest return from step h on
                Q = np.minimum(r / e.H + P @ V + bonus * left, left)
                pol[h], V = Q.argmax(1), Q.max(1)
            self.plan, self.last = pol, self.n.copy()
        return self.plan

    def learn(self, obs):
        for s, a, r, s2 in obs:
            self.n[s, a] += 1
            self.r[s, a] += r
            self.nn[s, a, s2] += 1


class Episodic:
    name = "episodic MDP"

    def __init__(self, truth):
        rng = np.random.default_rng(SEED + 2)
        self.S, self.A, self.H = 5, 3, 4
        self.P = rng.dirichlet(np.full(self.S, 0.3), size=(self.S, self.A))
        rewards = [rng.uniform(0, 1, size=(self.S, self.A)) for _ in range(2)]
        self.R = rewards[0]
        self.trusted = self.optimal()[1]                             # optimal for the simulator (environment 0)
        self.R = rewards[truth]
        self.cum = np.cumsum(self.P, 2)
        self.best = self.optimal()[0]
        self.memo = {}

    def learner(self, rng):
        return Optimistic(self, rng)

    def optimal(self):
        V, pol = np.zeros(self.S), np.zeros((self.H, self.S), dtype=int)
        for h in range(self.H - 1, -1, -1):
            Q = self.R / self.H + self.P @ V
            pol[h], V = Q.argmax(1), Q.max(1)
        return V[0], pol

    def loss(self, d):
        key = d.tobytes()
        if key not in self.memo:
            V, r = np.zeros(self.S), np.arange(self.S)
            for h in range(self.H - 1, -1, -1):
                V = self.R[r, d[h]] / self.H + (self.P[r, d[h]] @ V)
            self.memo[key] = self.best - V[0]
        return self.memo[key]

    def play(self, d, rng):
        s, out, tot, u = 0, [], 0.0, rng.random((self.H, 2))
        for h in range(self.H):
            a = d[h][s]
            r = float(u[h, 0] < self.R[s, a])
            s2 = min(int(np.searchsorted(self.cum[s, a], u[h, 1])), self.S - 1)
            out.append((s, a, r, s2))
            tot += r / self.H
            s = s2
        return tot, out


def alone(args):
    Env, truth, T, seed = args
    env, rng = Env(truth), np.random.default_rng([SEED, seed])
    U, reg = env.learner(rng), np.zeros(T)
    for t in range(T):
        d = U.decide()
        reg[t] = env.loss(d)
        U.learn(env.play(d, rng)[1])
    return np.cumsum(reg)


def insured(args):
    Env, truth, T, h, c, seed = args
    env, rng = Env(truth), np.random.default_rng([SEED, seed])
    eps = c / (h * h * T)
    assert eps <= 0.25 + 1e-9
    U, S, reg, stop = env.learner(rng), 0.0, 0.0, T
    for t in range(T):
        if stop == T and rng.random() >= eps:
            reg += env.loss(env.trusted)
            S -= env.play(env.trusted, rng)[0] / (1 - eps)
            continue
        d = U.decide()
        y, obs = env.play(d, rng)
        reg += env.loss(d)
        U.learn(obs)
        if stop == T:
            S += y / eps
            if S > 3 * h * T:
                stop, U = t + 1, env.learner(rng)
    return reg, stop


def main():
    runs = 8
    with Pool(4) as pool:
        for Env, T in ((ContextualEnv, 30000), (Episodic, 30000)):
            curves = {}
            for truth in (0, 1):
                curves[truth] = np.mean(pool.map(alone, [(Env, truth, T, 10 + s) for s in range(runs)]), 0)
            need = max((curves[k] ** 2 / np.arange(1, T + 1)).max() for k in curves)
            c = max(math.log(T), 2 * need)
            h0 = 2 * math.sqrt(c / T)
            print(f"{Env.name}: T={T}, {runs} runs; largest (regret of U)^2/n over n and both environments {need:.1f}; "
                  f"c={c:.1f}, sqrt(cT)={math.sqrt(c * T):.0f}, least h={h0:.4f}", flush=True)
            for truth, name in ((0, "right"), (1, "wrong")):
                env = Env(truth)
                base = T * env.loss(env.trusted)
                print(f"  trust {name}: B alone {base:7.0f}   U alone {curves[truth][-1]:6.0f}")
                for mult in (1, 2, 4):
                    h = h0 * mult
                    if h > 1:
                        continue
                    out = pool.map(insured, [(Env, truth, T, h, c, 100 + s) for s in range(runs)])
                    r, stop = np.mean([o[0] for o in out]), np.mean([o[1] for o in out])
                    b1 = base + 4 * c / h * max(1, base / math.sqrt(c * T))
                    print(f"    h={h:.3f}: insured {r:7.0f} (sd {np.std([o[0] for o in out]):5.0f})  mean stop {stop:7.0f}"
                          f"  bounds {b1:8.0f} and {6 * h * T:8.0f}  ok={r <= b1 and r <= 6 * h * T}", flush=True)


if __name__ == "__main__":
    main()
