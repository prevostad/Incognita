"""Simulation of Rounded-Transfer^+ (refined grid M_t = ceil(sqrt(log(t v 3))), bonus
omega(m) = kappa*(m+1)*log(m+1) with kappa = 0.05, thm:fast) and of the refined-grid learner on a
too-fine grid (M_t = ceil(80 * log(t v 3)), illustrating prop:grid-barrier) on ex:instance.

Usage: python3 sim_refined13.py MODE C T RUNS SEED
  MODE in {'rfast', 'barrier'}
All the runs of the paper: rfast13.py (figure fig:counts) and barrier13.py (grid that is too fine).

The index is found by bisection on the threshold mu. Each test "is there a pair (q, q') with
mean(q) >= mu, TV(q, q') <= L and N KL(r, q) + N' KL(r', q') <= delta?" is decided from both sides
(class FastTVIndex): "no" rests on a value of the dual of thm:tv-dual above delta, "yes" on an
explicit pair that satisfies the constraints and has cost at most delta. In particular an index is
declared finite only when such a pair is found at mu = 0. (Until version 2 of the paper, "yes"
rested on a dual maximisation by SLSQP that sometimes stopped too early: erratum E4.)
"""
import sys
import time
import numpy as np

L = 0.11
CHECK = [10, 20, 50, 100, 200, 300, 500, 1000, 2000, 3000]


def draw(k, rng, size):
    u = rng.random(size)
    v = rng.random(size)
    if k == 0:
        return np.where(u < 0.8, 0.45 + 0.1 * v, 0.95 + 0.05 * v)
    return np.where(u < 0.98, 0.45 + 0.1 * v, np.where(u < 0.99, 0.1 * v, 0.9 + 0.1 * v))


def round_to_grid(x, w, M):
    j = np.minimum(np.floor(M * x).astype(int), M - 1)
    return j + (w < M * x - j).astype(int)


class FastTVIndex:
    """The index of eq:index for d = TV on the grid ys, by bisection on mu.

    The least cost at mu is the maximum of the concave dual G(lam, eta, v) of thm:tv-dual. We
    minimise the cost plus eps * (sum over the cells of -log q - log q') by Newton's method on its
    dual, for eps decreasing to 0: the penalised dual is differentiable, while G is not (cells
    charged by one sample only). At every point the value of G is a lower bound of the least cost, and
    the minimising pair of the Lagrangian, normalised, is a candidate pair, used only after its
    constraints are checked."""

    # statistics over all the tests: decided by a dual value, by a feasible pair, not decided
    stats = {'dual': 0, 'pair': 0, 'undecided': 0}

    def __init__(self, L_val):
        self.L = L_val
        self.prev_u = None
        self.prev_M = None

    def is_definitely_empty(self, r, r2, n, n2, delta):
        """The sufficient condition of lem:almost-empty."""
        if n2 > 0 and n > 0:
            theta = float(np.sum(r[r2 > 0]))
            if (1.0 - theta) - np.sqrt(delta / (2.0 * n)) - delta / n2 > self.L + 1e-9:
                return True
        return False

    def bounds(self, ys, r, r2, n, n2, mu, delta=None, gap=1e-9):
        """(lo, up) with lo <= least cost at mu <= up; stops as soon as lo > delta or up <= delta."""
        if float(r @ ys) >= mu and 0.5 * float(np.sum(np.abs(r - r2))) <= self.L:
            return 0.0, 0.0
        L_val, S = self.L, float(n + n2)
        cells = (r > 0) | (r2 > 0)
        cells[-1] = True                 # the cell y = 1 can receive mass at no cost
        r, r2, dy = r[cells], r2[cells], ys[cells] - mu
        xp, cp = n * r, n2 * r2
        p1, p2 = xp > 0, cp > 0
        xp1, cp2, r_1, r2_2 = xp[p1], cp[p2], r[p1], r2[p2]
        b = 1.0 - mu

        def value(z, x, c, eps):
            """Penalised dual at z with the weights x, c, and the pair (q, q')."""
            lam, eta, v = z
            if min(lam, eta, v) <= 0:
                return -np.inf, None
            A = S - v - eta * L_val - lam * dy
            w = A + v
            if A[-1] + eta <= 0 or w[-1] <= 0:
                return -np.inf, None
            R1 = (v - eta) * x > (A + eta) * c
            R2 = v * x < A * c
            R3 = ~(R1 | R2)
            w1 = np.where(R1, A + eta, np.where(R2, A, x * w / (x + c)))
            w2 = np.where(R1, v - eta, np.where(R2, v, c * w / (x + c)))
            F = float(x @ np.log(w1) + c @ np.log(w2)) + eps * float(np.log(z).sum())
            return F, (x / w1, c / w2, R1, R2, R3, A)

        def dual_value(z, A):
            """G(z), the integrand of thm:tv-dual with the original weights."""
            _, eta, v = z
            w = A + v
            R1 = (v > eta) & ((v - eta) * xp > (A + eta) * cp)
            R2 = (A > 0) & (v * xp < A * cp)
            tot = np.where(xp + cp > 0, xp + cp, 1.0)
            w1 = np.where(R1, A + eta, np.where(R2, A, xp * w / tot))[p1]
            w2 = np.where(R1, v - eta, np.where(R2, v, cp * w / tot))[p2]
            return float(xp1 @ np.log(w1 / n) + cp2 @ np.log(w2 / n2))

        def pair_cost(q, q2):
            """Cost of the pair made feasible: normalised, the missing mass of q' put at y = 1, then
            both laws mixed with the Dirac mass at 1, which raises the mean and lowers TV."""
            m = q.sum()
            q, q2 = q / m, q2 / m
            if q2.sum() < 1.0:
                q2[-1] += 1.0 - q2.sum()
            else:
                q2 = q2 / q2.sum()
            m, tv = float(q @ dy), float(np.maximum(q - q2, 0.0).sum())
            t = max(0.0, 1.0 - L_val / tv if tv > L_val else 0.0, -m / (b - m) if m < 0 else 0.0)
            if t > 0:
                q, q2 = (1.0 - t) * q, (1.0 - t) * q2
                q[-1] += t
                q2[-1] += t
            return float(xp1 @ np.log(r_1 / q[p1]) + cp2 @ np.log(r2_2 / q2[p2]))

        lo, up = 0.0, np.inf
        z = np.array([0.1 * S / b, 0.1 * S, 0.5 * S])
        eps = 0.1 * S / len(xp)
        while True:
            x, c = xp + eps, cp + eps
            F, d = value(z, x, c, eps)
            for _ in range(60):
                q, q2, R1, R2, R3, A = d
                sq = q.sum()
                g = np.array([-(q @ dy), (q - q2)[R1].sum() - L_val * sq, q2.sum() - sq]) + eps / z
                # Hessian of the opposite: one term per cell and marginal
                wa = q * q / np.where(R3, x + c, x)
                a = np.stack([-dy, R1 - L_val, R3 - 1.0])
                H = (a * wa) @ a.T
                h1, h2 = float((q2 * q2 / c)[R1].sum()), float((q2 * q2 / c)[R2].sum())
                H[1, 1] += h1
                H[2, 2] += h1 + h2
                H[1, 2] -= h1
                H[2, 1] -= h1
                H[[0, 1, 2], [0, 1, 2]] += eps / z**2
                step = np.linalg.solve(H, g)
                dec = float(g @ step)
                if dec < 1e-16 * eps:
                    break
                t = 1.0
                while t > 1e-10:
                    F1, d1 = value(z + t * step, x, c, eps)
                    # near the maximum (dec small) F is flat to rounding errors: full step
                    if F1 >= F + 0.1 * t * dec or (dec < 1e-4 * eps and F1 > -np.inf):
                        break
                    t *= 0.5
                else:
                    break
                z, F, d = z + t * step, F1, d1
            lo = max(lo, dual_value(z, d[5]))
            up = min(up, pair_cost(d[0], d[1]))
            if (delta is not None and (lo > delta or up <= delta)) or up - lo <= gap * max(1.0, lo) or eps < 1e-12 * S:
                return lo, up
            eps *= 0.05

    def feasible(self, ys, r, r2, n, n2, mu, delta):
        """Is there a pair of cost at most delta at the threshold mu?"""
        if mu >= 1.0 - 1e-12:
            return bool(r[-1] >= 1.0 - 1e-15)
        lo, up = self.bounds(ys, r, r2, n, n2, mu, delta)
        if lo > delta:
            self.stats['dual'] += 1
            return False
        self.stats['pair' if up <= delta else 'undecided'] += 1
        return bool(up <= delta)

    def solve(self, ys, r, r2, n, n2, delta, M, tol=2e-4):
        if self.is_definitely_empty(r, r2, n, n2, delta):
            self.prev_u = None
            return -np.inf
        if self.prev_M != M:
            self.prev_u = None
            self.prev_M = M

        def ok(mu):
            return self.feasible(ys, r, r2, n, n2, mu, delta)

        lo, hi = 0.0, 1.0 - 1e-6
        if self.prev_u is not None and 0.0 < self.prev_u < 1.0 - 1e-5:
            step = 0.01
            if ok(self.prev_u):
                lo = self.prev_u
                while lo + step < 1.0 - 1e-6:
                    if not ok(lo + step):
                        hi = lo + step
                        break
                    lo = lo + step
                    step *= 2.0
            else:
                hi = self.prev_u
                found_lo = False
                while hi - step > 0.0:
                    if ok(hi - step):
                        lo = hi - step
                        found_lo = True
                        break
                    hi = hi - step
                    step *= 2.0
                if not found_lo and not ok(0.0):
                    self.prev_u = None
                    return -np.inf
        elif not ok(0.0):
            self.prev_u = None
            return -np.inf

        while hi - lo > tol:
            mid = 0.5 * (lo + hi)
            if ok(mid):
                lo = mid
            else:
                hi = mid
        self.prev_u = lo
        return lo


def rate_base(t):
    t = max(t, 3)
    return np.log(t) + np.log(np.log(t))


def run_sim(mode, c, T, seed, rec=None):
    """One run; if rec is a list, appends at each round t > K the pair (index of arm 1 empty, index of
    arm 2 empty). Recording draws no random number, so it does not change the run."""
    rng = np.random.default_rng(seed)
    K = 2
    n2 = int(np.floor(c * np.log(T)))
    src_x = [draw(k, rng, n2) for k in range(K)]
    src_w = [rng.random(n2) for k in range(K)]
    tgt_x = [np.empty(T) for _ in range(K)]
    tgt_w = [np.empty(T) for _ in range(K)]
    N = np.zeros(K, int)
    idx = [FastTVIndex(L) for _ in range(K)]
    out = []

    cur_M = -1
    ys = None
    src_r = None
    cnt = None
    last_a = -1

    for t in range(1, T + 1):
        if t <= K:
            a = t - 1
        else:
            if mode == 'rfast':
                M_t = int(np.ceil(np.sqrt(np.log(max(t - 1, 3)))))
                d = rate_base(t - 1) + 0.05 * (M_t + 1) * np.log(M_t + 1)
            elif mode == 'barrier':
                M_t = int(np.ceil(80.0 * np.log(max(t - 1, 3))))
                d = rate_base(t - 1)
            else:
                raise ValueError(mode)

            grid_changed = (M_t != cur_M)
            if grid_changed:
                cur_M = M_t
                ys = np.linspace(0.0, 1.0, cur_M + 1)
                src_r = [np.bincount(round_to_grid(src_x[k], src_w[k], cur_M), minlength=cur_M + 1) / max(n2, 1)
                         for k in range(K)]
                cnt = [np.bincount(round_to_grid(tgt_x[k][:N[k]], tgt_w[k][:N[k]], cur_M), minlength=cur_M + 1).astype(float)
                       for k in range(K)]

            # Exact 2-call short-circuit when grid unchanged and arm 0 was clearly ahead of arm 1
            a = None
            if (not grid_changed and last_a == 0 and idx[0].prev_u is not None
                    and idx[1].prev_u is not None and idx[0].prev_u > idx[1].prev_u + 0.005):
                u_mid = min(idx[1].prev_u + 0.002, 0.5 * (idx[0].prev_u + idx[1].prev_u))
                if (not idx[1].feasible(ys, cnt[1] / N[1], src_r[1], N[1], n2, u_mid, d)
                        and idx[0].feasible(ys, cnt[0] / N[0], src_r[0], N[0], n2, u_mid, d)):
                    a = 0
                    if rec is not None:
                        e2 = not idx[1].feasible(ys, cnt[1] / N[1], src_r[1], N[1], n2, 0.0, d)
                        rec.append((False, bool(e2)))

            if a is None:
                U = np.array([idx[k].solve(ys, cnt[k] / N[k], src_r[k], N[k], n2, d, cur_M) for k in range(K)])
                if rec is not None:
                    rec.append((bool(U[0] == -np.inf), bool(U[1] == -np.inf)))
                if np.all(U == -np.inf):
                    a = int(rng.integers(0, K))
                else:
                    best = np.flatnonzero(U >= U.max() - 2e-4)
                    a = int(rng.choice(best))

        last_a = a
        x = float(draw(a, rng, 1)[0])
        w = float(rng.random())
        tgt_x[a][N[a]] = x
        tgt_w[a][N[a]] = w
        if cur_M > 0:
            cnt[a][round_to_grid(np.array([x]), np.array([w]), cur_M)[0]] += 1.0
        N[a] += 1
        if t in CHECK:
            out.append(int(N[1]))
    return out


if __name__ == '__main__':
    mode, c, T, runs, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    t0 = time.time()
    for i in range(runs):
        res = run_sim(mode, c, T, seed + i)
        print(mode, c, seed + i, *res, flush=True)
    print(f"# elapsed {time.time()-t0:.1f}s, tests {FastTVIndex.stats}", file=sys.stderr)
