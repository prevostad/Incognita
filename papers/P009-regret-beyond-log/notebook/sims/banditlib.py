"""Common library of the numerical experiments of the paper (section sec:examples).

Gaussian rewards with unit variance. Pure numpy (no numba), vectorised over "lanes": a lane is one run of one
instance, so that many runs and many instances advance together, one round at a time.

Conventions (those of the paper):
* t := number of rounds already played; the policy chooses the arm of round t + 1;
  N[l, k] := number of pulls of arm k in rounds 1..t; every arm is pulled once in rounds 1..K.
* Common random numbers (stack model): the n-th reward of arm k in run r is
  X = mu_k + Z(seed, r, k, n), with Z a deterministic function of (seed, r, k, n) (splitmix64 + Box-Muller):
  the same for every algorithm and every instance.
* Importance sampling (optional, unbiased): the stack of the optimal arm (arm 0) of run r is drawn from a
  defensive mixture: with probability 1/2 the true law; otherwise, for one component i, its first n_i
  standard parts get the drift -theta_i.  The run then carries the weight
      w = 1 / (pi_0 + sum_i pi_i exp(-theta_i S_{n_i} - n_i theta_i^2 / 2)) <= 1 / pi_0 = 2,
  where S_n is the sum of the first n (drawn) standard parts of the stack; E_P[f] = E_Q[w f] for every
  function f of the run.  It makes the rare early failures of the optimal arm frequent, and the weight
  corrects for it.  Expectations are estimated by the self-normalised ratio sum(w f) / sum(w) (wmean_se).
"""
import math
import numpy as np

# ---------------------------------------------------------------------------------- random numbers
U = np.uint64
GOLD = U(0x9E3779B97F4A7C15)
C1 = U(0xBF58476D1CE4E5B9)
C2 = U(0x94D049BB133111EB)
MSTEP = U(0xD1B54A32D192ED03)          # odd multiplier of the pull index n
S30, S27, S31, S32 = U(30), U(27), U(31), U(32)
LOW32 = U(0xFFFFFFFF)
INV32 = 1.0 / 4294967296.0


def splitmix(x):
    """splitmix64 finaliser, elementwise on a uint64 array (wraps mod 2^64)."""
    z = x + GOLD
    z = (z ^ (z >> S30)) * C1
    z = (z ^ (z >> S27)) * C2
    return z ^ (z >> S31)


def stack_keys(seed, runs, arms):
    """Key of the stack (seed, run, arm); runs, arms broadcastable integer arrays."""
    r = np.asarray(runs).astype(np.uint64)
    a = np.asarray(arms).astype(np.uint64)
    s = splitmix(np.full(1, seed, dtype=np.uint64))[0]
    return splitmix(splitmix(s + r) + a * GOLD + U(1))


def normal_from_keys(keys, n):
    """Z(seed, r, k, n) for stack keys `keys` and pull indices `n` (n >= 1), standard normal (Box-Muller on
    the two 32-bit halves of one splitmix64 output; |Z| <= 6.66)."""
    z = splitmix(keys + np.asarray(n).astype(np.uint64) * MSTEP)
    u1 = ((z >> S32).astype(np.float64) + 1.0) * INV32          # (0, 1]
    u2 = (z & LOW32).astype(np.float64) * INV32                 # [0, 1)
    return np.sqrt(-2.0 * np.log(u1)) * np.cos(2.0 * math.pi * u2)


def uniform_from_key(seed, runs, salt):
    """One uniform in [0, 1) per run (component choice of the importance sampling)."""
    k = stack_keys(seed, runs, np.full_like(np.asarray(runs), 1000 + salt))
    z = splitmix(k)
    return (z >> U(11)).astype(np.float64) * (1.0 / 9007199254740992.0)


# ------------------------------------------------------------------------------ importance sampling
def is_components(T):
    """Defensive mixture for the stack of the optimal arm: (pi, theta, n), component 0 untilted.
    Component i drifts the first n_i standard parts by -theta_i, theta_i := 1.1 sqrt(2 l / n_i) with
    l := log T - 1.5 log log T: the optimal index then falls to about its mean after n_i pulls."""
    L = math.log(T)
    lev = L - 1.5 * math.log(L)
    ns = [n for n in (1, 3, 8, 20, 50, 130, 350, 1000) if n <= max(1, T // 20)]
    th = [1.1 * math.sqrt(2.0 * lev / n) for n in ns]
    m = len(ns)
    pi = np.array([0.5] + [0.5 / m] * m)
    theta = np.array([0.0] + th)
    nn = np.array([0] + ns, dtype=np.int64)
    return pi, theta, nn


def is_draw(seed, runs, T, use_is=True):
    """Component of each run: returns (theta_run, n_run) (drift and length of the tilt of the optimal stack)."""
    runs = np.asarray(runs)
    if not use_is:
        return np.zeros(runs.shape), np.zeros(runs.shape, dtype=np.int64)
    pi, theta, nn = is_components(T)
    u = uniform_from_key(seed, runs, 7)
    c = np.searchsorted(np.cumsum(pi), u, side="right")
    c = np.minimum(c, len(pi) - 1)
    return theta[c], nn[c]


def is_weight(T, partial_sums):
    """w from the sums S_{n_i} of the first n_i drawn standard parts (array (..., m+1), column 0 unused)."""
    pi, theta, nn = is_components(T)
    acc = np.full(partial_sums.shape[:-1], pi[0])
    for i in range(1, len(pi)):
        e = -theta[i] * partial_sums[..., i] - nn[i] * theta[i] ** 2 / 2.0
        acc = acc + pi[i] * np.exp(np.minimum(e, 700.0))
    return 1.0 / acc


def optimal_stack_weights(seed, runs, T, theta_r, n_r, key_opt):
    """IS weight of each run, from the first max(n_i) parts of the optimal stack (drawn under the proposal)."""
    pi, theta, nn = is_components(T)
    runs = np.asarray(runs)
    nmax = int(nn.max())
    S = np.zeros(runs.shape)
    ps = np.zeros(runs.shape + (len(pi),))
    targets = {int(n): i for i, n in enumerate(nn) if n > 0}
    for n in range(1, nmax + 1):
        z = normal_from_keys(key_opt, n) - theta_r * (n <= n_r)
        S = S + z
        if n in targets:
            ps[..., targets[n]] = S
    return is_weight(T, ps)


# --------------------------------------------------------------------------------------- levels
def log_plus(x):
    return np.log(np.maximum(x, 1.0))


def level_ma3(T, K, kappa=16.0, c=0.5, gam=1.0, Y0=3.0, vs=0.0, vth=1.0):
    """lambda_T(n), n = 0..T (entry 0 unused), MA-3 of the paper (Algorithm alg:ma3), frozen values by default:
    ell_T := max{c + 1/2, log T - 1.5 log log T - log_+ log log T - vs};
    P_T(n) := ell_T + vth log_+(ell_T / n); M_T(n) := c + log(1 + y) + gam log(1 + min{log(1 + y), Y0}),
    y := T / (kappa K n); lambda_T := min{P_T, M_T}."""
    L = math.log(T)
    ell = max(c + 0.5, L - 1.5 * math.log(L) - max(math.log(math.log(L)), 0.0) - vs)
    n = np.arange(T + 1, dtype=np.float64)
    n[0] = 1.0
    P = ell + vth * log_plus(ell / n)
    l1y = np.log1p(T / (kappa * K * n))
    M = c + l1y + gam * np.log1p(np.minimum(l1y, Y0))
    lam = np.minimum(P, M)
    lam[0] = 0.0
    return lam


def bonus_table(T, K, alg):
    """Frozen bonus beta[n] (index = mean + beta[n]) for n = 0..T; beta[0] = +inf."""
    n = np.arange(T + 1, dtype=np.float64)
    n[0] = 1.0
    if alg == "MA-3":
        lam = level_ma3(T, K)
        b = np.sqrt(2.0 * lam / n)
    elif alg == "KL-UCB-switch":
        # GHMS22, known horizon: level log_+(T / (K n)); with the Gaussian divergence its KL-UCB+ and MOSS
        # indices coincide: mean + sqrt(2 log_+(T/(K n)) / n).
        b = np.sqrt(2.0 * log_plus(T / (K * n)) / n)
    elif alg == "MOSS":
        # AB09 (Figure 3) for 1-subgaussian rewards (Lattimore-Szepesvari, Algorithm 7):
        # mean + sqrt(4 log_+(T/(K n)) / n).
        b = np.sqrt(4.0 * log_plus(T / (K * n)) / n)
    else:
        raise ValueError(alg)
    b[0] = np.inf
    return b


def ucbr_level(t, beta=0.5, kappa=0.0, lmin=1.0):
    """ell(t) of (eq:level): max{lmin, log t - beta log log t - kappa} for t >= 3, ell(1) = ell(2) := ell(3)."""
    t = max(t, 3)
    lt = math.log(t)
    return max(lmin, lt - beta * math.log(lt) - kappa)


FROZEN = ("MA-3", "KL-UCB-switch", "MOSS")
ANYTIME = ("UCB-R", "TS", "IMED")
OTHER = ("ADA-UCB",)            # known horizon, not an index strategy (its index uses the counts of the other arms)
ALGS = FROZEN + ANYTIME + OTHER


def logbar(x):
    """Lattimore (2018), Notation: logbar(x) := log((x + e) log^{1/2}(x + e))."""
    y = x + math.e
    return np.log(y) + 0.5 * np.log(np.log(y))


# --------------------------------------------------------------------------------------- engine
def simulate(alg, mus, T, runs, seed, use_is=True, checkpoints=None, ts_seed=12345):
    """Run `alg` on lanes. mus: (L, K) means, arm 0 optimal (mus[:, 0] > mus[:, k] for k >= 1);
    runs: (L,) run indices (stacks Z(seed, run, k, n)); returns dict with
      N: (L, K) counts at T;  w: (L,) importance weights (1 without IS);
      reg: (L, C) pseudo-regret sum_k Delta_k N_k(t) at the checkpoints t (if given)."""
    mus = np.asarray(mus, dtype=np.float64)
    L, K = mus.shape
    lane = np.arange(L)
    runs = np.asarray(runs)
    keys = stack_keys(seed, runs[:, None], np.arange(K)[None, :])           # (L, K)
    theta_r, n_r = is_draw(seed, runs, T, use_is)
    w = optimal_stack_weights(seed, runs, T, theta_r, n_r, keys[:, 0]) if use_is else np.ones(L)
    D = mus.max(axis=1, keepdims=True) - mus
    # rounds 1..K: every arm once
    Z = normal_from_keys(keys, 1)
    Z[:, 0] -= theta_r * (n_r >= 1)
    S = mus + Z
    N = np.ones((L, K), dtype=np.int64)
    ck = None if checkpoints is None else np.asarray(sorted(set(int(c) for c in checkpoints)))
    reg = None if ck is None else np.zeros((L, len(ck)))
    ci = 0
    if ck is not None:
        while ci < len(ck) and ck[ci] <= K:
            reg[:, ci] = (D * N).sum(axis=1) if ck[ci] == K else 0.0
            ci += 1
    rng = np.random.default_rng(ts_seed)
    if alg in FROZEN:
        beta = bonus_table(T, K, alg)
        Ui = S / N + beta[N]
    logN = np.zeros((L, K))
    sqN = np.ones((L, K))
    for t in range(K, T):
        if alg in FROZEN:
            A = np.argmax(Ui, axis=1) if K > 2 else (Ui[:, 1] > Ui[:, 0]).astype(np.int64)
        elif alg == "UCB-R":
            ell = ucbr_level(t)
            lam = ell + np.maximum(math.log(ell) - logN, 0.0)                 # vth = 1
            idx = S / N + np.sqrt(2.0 * lam / N)
            A = np.argmax(idx, axis=1) if K > 2 else (idx[:, 1] > idx[:, 0]).astype(np.int64)
        elif alg == "TS":
            idx = S / N + rng.standard_normal((L, K)) / sqN
            A = np.argmax(idx, axis=1) if K > 2 else (idx[:, 1] > idx[:, 0]).astype(np.int64)
        elif alg == "IMED":
            mu = S / N
            d = mu.max(axis=1, keepdims=True) - mu
            I = 0.5 * N * d * d + logN
            A = np.argmin(I, axis=1) if K > 2 else (I[:, 1] < I[:, 0]).astype(np.int64)
        elif alg == "ADA-UCB":
            # Lattimore (2018), Section 2: gamma_i = mu_i + sqrt(2 / T_i * logbar(n / H_i)),
            # H_i := T_i K_i, K_i := sum_j min{1, sqrt(T_j / T_i)}, i.e. H_i = sum_j min{T_i, sqrt(T_i T_j)}
            sq = np.sqrt(N)
            H = np.minimum(N[:, :, None], sq[:, :, None] * sq[:, None, :]).sum(axis=2)
            idx = S / N + np.sqrt(2.0 / N * logbar(T / H))
            A = np.argmax(idx, axis=1) if K > 2 else (idx[:, 1] > idx[:, 0]).astype(np.int64)
        else:
            raise ValueError(alg)
        n_new = N[lane, A] + 1
        z = normal_from_keys(keys[lane, A], n_new)
        z -= theta_r * ((A == 0) & (n_new <= n_r))
        S[lane, A] += mus[lane, A] + z
        N[lane, A] = n_new
        if alg in FROZEN:
            Ui[lane, A] = S[lane, A] / n_new + beta[n_new]
        elif alg in ("UCB-R", "IMED"):
            logN[lane, A] = np.log(n_new)
        elif alg == "TS":
            sqN[lane, A] = np.sqrt(n_new)
        if ck is not None:
            while ci < len(ck) and ck[ci] == t + 1:
                reg[:, ci] = (D * N).sum(axis=1)
                ci += 1
    out = {"N": N, "w": w}
    if ck is not None:
        out["reg"] = reg
        out["t"] = ck
    return out


def wmean_se(x, w, axis=0):
    """Self-normalised importance-sampling estimate sum(w x) / sum(w) along `axis` and its standard error
    (delta method: sqrt(sum w^2 (x - m)^2) / sum w).  Consistent, bias O(1/R); unlike mean(w x) it does not
    carry the variance of the weights when x is nearly constant."""
    x = np.asarray(x, dtype=np.float64)
    w = np.asarray(w, dtype=np.float64)
    shape = [1] * x.ndim
    shape[axis] = -1
    if w.ndim == 1:
        w = w.reshape(shape)
    sw = w.sum(axis=axis, keepdims=True)
    m = (w * x).sum(axis=axis, keepdims=True) / sw
    se = np.sqrt((w ** 2 * (x - m) ** 2).sum(axis=axis, keepdims=True)) / sw
    return np.squeeze(m, axis=axis), np.squeeze(se, axis=axis)
