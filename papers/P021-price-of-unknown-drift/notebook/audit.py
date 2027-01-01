"""Checks of thm:value (Trust-and-Audit, lambda = 1): constants, and simulations on Bernoulli arms.

Part A: constants of the proof on a grid of (T, C).
Part B: known best mean (W = 0, cor:known-value): several base learners, good and bad.
Part C: an unknown best value, K = 2, estimated by plays of both arms; the error of the
        estimates and the size of |D - Lambda| on the good event.
Part D: full information (prop:experts).
Runs in about a minute.
"""
import math
import numpy as np

rng = np.random.default_rng(2027)


def levels(T, C):
    J = 0
    while 2 ** J * C < T:
        J += 1
    return J


def part_a():
    bad, n, worst = 0, 0, 0.0
    for T in sorted({int(3 * 1.07 ** i) for i in range(260)}):
        L = math.log(T)
        lo = math.sqrt(T * L)
        for x in np.linspace(0, 1, 60):
            C = lo ** (1 - x) * T ** x
            J, k = levels(T, C), math.ceil(16 * L)
            n += 1
            worst = max(worst, J * k / (28 * L * L))
            ok = J * k <= 28 * L * L and (J + 2) / T <= 2
            ok &= all(C / (2 * T) < 2.0 ** -j <= 0.5 for j in range(1, J + 1))
            bad += not ok
    print(f"A. constants: {bad} violations of {n}; largest Jk/(28 L^2) = {worst:.3f}")


def play(means, base, T, C, mu_hat):
    """One game with W = 0: B plays until D > 3C, then UCB from scratch.

    Returns loss of the game, loss of B alone in the whole game, switch time."""
    K, mus = len(means), max(means)
    Y = (rng.random((T, K)) < np.array(means)).astype(float)
    arms = base(T, means)
    r = Y[np.arange(T), arms]
    loss = mus - np.array(means)[arms]
    D = np.arange(1, T + 1) * mu_hat - np.cumsum(r)
    hit = np.nonzero(D > 3 * C)[0]
    tau = hit[0] + 1 if len(hit) else T
    total = loss[:tau].sum()
    if tau < T:
        total += ucb_loss(means, T - tau)
    return total, loss.sum(), tau


def ucb_loss(means, n):
    K, mus = len(means), max(means)
    N, S, out = np.zeros(K), np.zeros(K), 0.0
    for t in range(n):
        a = t if t < K else int(np.argmax(S / N + np.sqrt(2 * math.log(n) / N)))
        N[a] += 1
        S[a] += rng.random() < means[a]
        out += mus - means[a]
    return out


def fixed(a):
    return lambda T, means: np.full(T, a)


def late(frac):
    """A base learner that is right, then wrong from the round frac*T."""
    def f(T, means):
        arms = np.full(T, int(np.argmax(means)))
        arms[int(frac * T):] = int(np.argmin(means))
        return arms
    return f


def part_b():
    T = 2 ** 14
    L = math.log(T)
    C = math.sqrt(T * L)
    print(f"B. known best mean, T = {T}, C = {C:.0f}, bound min(2 R_B, 6C) + 3, 20 games each")
    for name, means, base in [
        ("best arm", [0.6, 0.5, 0.4], fixed(0)),
        ("gap 0.01", [0.6, 0.59, 0.4], fixed(1)),
        ("gap 0.1", [0.6, 0.5, 0.4], fixed(1)),
        ("gap 0.5", [0.9, 0.5, 0.4], fixed(2)),
        ("late 1/2", [0.6, 0.5, 0.4], late(0.5)),
        ("late 0.95", [0.9, 0.5, 0.1], late(0.95)),
    ]:
        out = np.array([play(means, base, T, C, max(means)) for _ in range(20)])
        R, RB = out[:, 0].mean(), out[:, 1].mean()
        bound = min(2 * RB, 6 * C) + 3
        print(f"   {name:10s} R = {R:7.1f}  R_B = {RB:7.1f}  bound = {bound:7.1f}  "
              f"switches {np.mean(out[:, 2] < T):.2f}  {'ok' if R <= bound else 'VIOLATION'}")


def part_c():
    """Estimates by m pulls of each arm, m = ceil(4/h^2): errors and identity (audit-error)."""
    T = 2 ** 22
    L = math.log(T)
    C = math.sqrt(T * L)
    J, k = levels(T, C), math.ceil(16 * L)
    games, wrong, medwrong, dev = 200, 0, 0, 0.0
    single = 0
    for g in range(games):
        mu = rng.uniform(0.1, 0.9, 2)
        mus = mu.max()
        hats = [1.0]
        for j in range(1, J + 1):
            h = 2.0 ** -j
            m = math.ceil(4 / h ** 2)
            est = (rng.binomial(m, mu[:, None], size=(2, k)) / m).max(axis=0)
            wrong += int((abs(est - mus) > h).sum())
            single += k
            hats.append(float(np.median(est)))
            medwrong += abs(hats[-1] - mus) > h
        # B alternates in blocks between the two arms; D against Lambda at the block ends
        n, lam, rew, j = 0, 0.0, 0, 0
        while n < T:
            a = rng.integers(2)
            b = min(int(2 ** j * C) - n, T - n, 20000)
            if b <= 0:
                j += 1
                continue
            rew += rng.binomial(b, mu[a])
            lam += b * (mus - mu[a])
            n += b
            dev = max(dev, abs(n * hats[j] - rew - lam) / (2 * C))
    print(f"C. T = {T}, J = {J}, k = {k}: single estimates wrong {wrong / single:.4f} (allowed 0.25), "
          f"medians wrong {medwrong} of {games * J}, largest |D - Lambda|/(2C) = {dev:.3f} (allowed 1)")


def part_d():
    """Full information (prop:experts): K experts, B compared with the best expert so far."""
    T, K = 2 ** 14, 20
    C = math.sqrt(T * math.log(K * T))
    eta = math.sqrt(8 * math.log(K) / T)
    print(f"D. full information, T = {T}, K = {K}, C = {C:.0f}, 20 games each; premium bound 3")
    for name, gap, late_at in [("best", 0.0, None), ("gap 0.02", 0.02, None), ("gap 0.1", 0.1, None),
                               ("gap 0.5", 0.5, None), ("late 1/2", 0.5, 0.5)]:
        R, RB, sw = [], [], 0
        for _ in range(20):
            mu = np.full(K, 0.4)
            mu[0] = 0.4 + gap
            b = 1 if late_at is None else 0
            X = (rng.random((T, K)) < mu).astype(float)
            arms = np.full(T, b)
            if late_at is not None:
                arms[int(late_at * T):] = 1
            S = np.cumsum(X, axis=0)
            D = S.max(axis=1) - np.cumsum(X[np.arange(T), arms])
            hit = np.nonzero(D > 3 * C)[0]
            tau = hit[0] + 1 if len(hit) else T
            loss = mu.max() - mu[arms]
            r = loss[:tau].sum()
            if tau < T:
                sw += 1
                P = np.vstack([np.zeros(K), S[tau:T - 1] - S[tau - 1]])
                P = np.exp(eta * (P - P.max(axis=1, keepdims=True)))
                P /= P.sum(axis=1, keepdims=True)
                r += (P @ (mu.max() - mu)).sum()
            R.append(r)
            RB.append(loss.sum())
        bound = min(2 * np.mean(RB), 6 * C) + 3
        print(f"   {name:10s} R = {np.mean(R):7.1f}  R_B = {np.mean(RB):7.1f}  bound = {bound:7.1f}  "
              f"switches {sw / 20:.2f}  {'ok' if np.mean(R) <= bound else 'VIOLATION'}")
    bad = 0
    for h in np.geomspace(1e-6, 1 / 36, 4000):
        d = 3 * h
        m = math.floor(1 / (128 * d * d))
        kl = -0.5 * math.log(1 - 4 * d * d)
        bad += not (m >= 1 and math.sqrt(m * kl / 2) <= 1 / 8 and m * d / 32 >= 1 / (24600 * h))
    print(f"   lower bound: {bad} violations of 4000 in the inequalities between constants")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
