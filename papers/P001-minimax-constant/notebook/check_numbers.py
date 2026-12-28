"""Erratum E5 (version 8): recomputation of the spectral values of rem:K2-size, of the maximum of the
dashed curve of Figure 1(b), and of the roundings. Run from notebook/: python3 check_numbers.py
(writes check_numbers_output.txt; four processes). Nothing here is certified."""
import multiprocessing as mp
import numpy as np


def L_spectral(d, n, du=0.0125, half=5.0, lam=1e-6):
    """L_eps(d, lam) of Definition K2-W (block-revealing recursion), eps = 1/n. The Gaussian
    expectations are applied to the trigonometric interpolant on [-half, half) (FFT)."""
    eps = 1.0 / n
    N = int(round(2 * half / du))
    u = -half + du * np.arange(N)
    w2 = (2 * np.pi * np.fft.rfftfreq(N, d=du)) ** 2

    def info(a, b):
        o1, o2 = a * eps, b * eps
        return (o1 * o2 + lam * (o1 + o2) / 4) / (o1 + o2 + lam)

    def smooth(F, s2):
        return np.fft.irfft(np.fft.rfft(F, axis=1) * np.exp(-0.5 * s2[:, None] * w2), n=N, axis=1)

    W = np.zeros((n, N))                      # diagonal a + b = n + 1, rows a = 1..n
    for k in range(n, 1, -1):                 # diagonal a + b = k, rows a = 1..k-1
        a = np.arange(1, k)
        b = k - a
        I = info(a, b)
        c = d * eps * np.exp(-2 * d * d * I)[:, None]
        A1 = c * np.exp(-2 * d * u) + smooth(W[1:k], info(a + 1, b) - I)
        A2 = c * np.exp(2 * d * u) + smooth(W[0:k - 1], info(a, b + 1) - I)
        W = np.minimum(A1, A2)
    s2 = info(1, 1)
    return float(np.sum(W[0] * np.exp(-u * u / (2 * s2))) * du / np.sqrt(2 * np.pi * s2))


def sup_d(args):
    n, d, du = args
    h = 0.03
    for _ in range(2):                        # vertex of the parabola through d - h, d, d + h
        y = [L_spectral(x, n, du) for x in (d - h, d, d + h)]
        d += 0.5 * h * (y[0] - y[2]) / (y[0] - 2 * y[1] + y[2])
        h /= 2
    return n, du, d, L_spectral(d, n, du)


def curve(args):
    """Dashed curve of Figure 1(b): the representation of V_K in figures.py, vectorised."""
    a, K, m, dl, seed = args
    rng = np.random.default_rng(seed)
    mu = a / 2
    M = rng.exponential(1.0, m) / a
    S, J, reg = np.zeros(m), np.zeros(m), np.zeros(m)
    idx = np.arange(m)
    level = 0.0
    while idx.size:
        step = np.minimum(dl, M[idx] - level)
        level += dl
        dS = rng.wald((K - 1) * step / mu, ((K - 1) * step) ** 2)
        dJ = rng.wald(step / mu, step ** 2)
        left = K - S[idx] - J[idx]
        over = dS + dJ >= left
        S[idx] += np.where(over, left / (dS + dJ), 1.0) * dS
        J[idx] += dJ
        done = over | (M[idx] <= level)
        reg[idx[done]] = S[idx[done]]
        idx = idx[~done]
    r = a * reg / K
    return a, dl, r.mean(), r.std() / np.sqrt(m)


def main():
    out = open("check_numbers_output.txt", "w")

    def say(s):
        print(s, flush=True)
        print(s, file=out, flush=True)

    with mp.Pool(4) as pool:
        say("1. sup over d of L_eps (spectral scheme, not certified)")
        jobs = [(50, 1.47, 0.0125), (50, 1.47, 0.00625), (100, 1.52, 0.0125), (100, 1.52, 0.00625),
                (200, 1.55, 0.0125), (400, 1.565, 0.0125)]
        for n, du, d, v in pool.imap(sup_d, jobs):
            say(f"   eps=1/{n} du={du}: {v:.6f} at d={d:.4f}")
        say(f"   not suprema: eps=1/50, d=1.50: {L_spectral(1.50, 50):.6f}; "
            f"eps=1/100, d=1.55: {L_spectral(1.55, 100):.6f}")
        say("2. dashed curve of Figure 1(b), K=10, 800000 samples per line")
        points = [(a, 2e-3) for a in (1.5, 1.6, 1.65, 1.7, 1.75)] + [(1.65, 1e-3)]
        jobs = [(a, 10, 50_000, dl, 1000 * i + r) for i, (a, dl) in enumerate(points) for r in range(16)]
        res = pool.map(curve, jobs, chunksize=1)
        for i in range(0, len(res), 16):
            b = res[i:i + 16]
            say(f"   a={b[0][0]} step={b[0][1]}: {np.mean([x[2] for x in b]):.4f}"
                f" +- {np.sqrt(np.sum([x[3] ** 2 for x in b])) / 16:.4f}")
    say("3. roundings")

    def lam(K):
        return np.exp(-(np.log(K) - (K - 1) * np.log(1 - 1 / K)) / (K - 1))

    us = 1.2564312086261697
    kap = np.sqrt(2) * (1 - np.exp(-us)) / np.sqrt(us)
    say(f"   kappa={kap:.6f} lambda_2={lam(2):.6f} lambda_10={lam(10):.6f} lambda_100={lam(100):.6f}")
    say(f"   ratio to sqrt(K-1)/27: {27 * kap * lam(2):.4f} (K=2) to {27 * kap:.4f}")
    say(f"   ratio to sqrt(K)/8: {8 * kap * lam(2) / np.sqrt(2):.4f} (K=2) to {8 * kap:.4f}")
    say(f"   ratio to sqrt(K)/10: {10 * kap * lam(2) / np.sqrt(2):.4f} (K=2) to {10 * kap:.4f}")
    say(f"   two arms, [BPR13] bound (Delta/4) sum exp(-t Delta^2): {0.25 * kap / np.sqrt(2):.4f} sqrt(T)")
    say(f"   1 - 0.774/1.275 = {1 - 0.774 / 1.275:.4f}")
    out.close()


if __name__ == "__main__":
    main()
