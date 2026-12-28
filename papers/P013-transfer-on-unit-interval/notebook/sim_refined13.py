"""Fast exact 3D-dual simulation of Rounded-Transfer^+ (refined grid M_t = ceil(sqrt(log(t v 3))),
bonus omega(m) = kappa*(m+1)*log(m+1) with kappa = 0.05, valid by exact type counting in thm:fast)
and of a too-fine grid (M_t = ceil(80 * log(t v 3)), illustrating prop:grid-barrier) on ex:instance.

Usage: python3 sim_refined13.py MODE C T RUNS SEED
  MODE in {'rfast', 'barrier'}
The runs of the barrier with the rounds at which each index is empty: barrier13.py.
"""
import sys
import time
import numpy as np
from scipy.optimize import minimize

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


def dual_obj_grad_tv(params, ys, r, r2, n, n2, mu, L_val):
    lam, eta, v = params
    S = n + n2
    u = S - v - eta * L_val
    A1 = u - lam * (1.0 - mu)
    if lam < -1e-12 or eta < -1e-12 or v < -1e-12 or A1 + eta < -1e-12 or A1 + v < -1e-12:
        return 1e12, np.zeros(3)

    xp = n * r
    cpp = n2 * r2
    tot = xp + cpp
    mask = tot > 0
    if not np.any(mask):
        return 0.0, np.zeros(3)

    xp_m = xp[mask]
    cpp_m = cpp[mask]
    A_m = u - lam * (ys[mask] - mu)
    y_m = ys[mask]
    tot_m = tot[mask]

    r1 = (v > eta) & ((v - eta) * xp_m > (A_m + eta) * cpp_m)
    r2_m = (A_m > 0) & (v * xp_m < A_m * cpp_m)
    r3 = ~(r1 | r2_m)

    w1 = np.empty_like(A_m)
    w2 = np.empty_like(A_m)
    if np.any(r1):
        w1[r1] = A_m[r1] + eta
        w2[r1] = v - eta
    if np.any(r2_m):
        w1[r2_m] = A_m[r2_m]
        w2[r2_m] = v
    if np.any(r3):
        Av = A_m[r3] + v
        w1[r3] = xp_m[r3] * Av / tot_m[r3]
        w2[r3] = cpp_m[r3] * Av / tot_m[r3]

    pos1 = xp_m > 0
    pos2 = cpp_m > 0
    if np.any(pos1 & (w1 <= 1e-300)) or np.any(pos2 & (w2 <= 1e-300)):
        return 1e12, np.zeros(3)

    val = 0.0
    if np.any(pos1):
        val += np.sum(xp_m[pos1] * np.log(w1[pos1] / n))
    if np.any(pos2):
        val += np.sum(cpp_m[pos2] * np.log(w2[pos2] / n2))

    dlam = deta = dv = 0.0
    if np.any(r1):
        q1 = np.where(xp_m[r1] > 0, xp_m[r1] / w1[r1], 0.0)
        q2 = np.where(cpp_m[r1] > 0, cpp_m[r1] / w2[r1], 0.0)
        dlam += -np.sum(q1 * (y_m[r1] - mu))
        deta += np.sum(q1 * (1.0 - L_val)) - np.sum(q2)
        dv += -np.sum(q1) + np.sum(q2)
    if np.any(r2_m):
        q1 = np.where(xp_m[r2_m] > 0, xp_m[r2_m] / w1[r2_m], 0.0)
        q2 = np.where(cpp_m[r2_m] > 0, cpp_m[r2_m] / w2[r2_m], 0.0)
        dlam += -np.sum(q1 * (y_m[r2_m] - mu))
        deta += -L_val * np.sum(q1)
        dv += -np.sum(q1) + np.sum(q2)
    if np.any(r3):
        s3 = tot_m[r3] / (A_m[r3] + v)
        dlam += -np.sum(s3 * (y_m[r3] - mu))
        deta += -L_val * np.sum(s3)
    return -val, -np.array([dlam, deta, dv])


class FastTVIndex:
    def __init__(self, L_val):
        self.L = L_val
        self.prev_u = None
        self.prev_z = None
        self.prev_M = None

    def is_definitely_empty(self, r, r2, n, n2, delta):
        if n2 > 0 and n > 0:
            theta = float(np.sum(r[r2 > 0]))
            if (1.0 - theta) - np.sqrt(delta / (2.0 * n)) - delta / n2 > self.L + 1e-9:
                return True
        return False

    def cost(self, ys, r, r2, n, n2, mu, warm=None):
        if mu >= 1.0 - 1e-12:
            return 0.0 if r[-1] >= 1.0 - 1e-15 else np.inf, None
        S = float(n + n2)
        L_val = self.L
        cons = [
            {'type': 'ineq', 'fun': lambda z: S - z[2] + z[1] * (1.0 - L_val) - z[0] * (1.0 - mu),
             'jac': lambda z: np.array([-(1.0 - mu), 1.0 - L_val, -1.0])},
            {'type': 'ineq', 'fun': lambda z: S - z[1] * L_val - z[0] * (1.0 - mu),
             'jac': lambda z: np.array([-(1.0 - mu), -L_val, 0.0])},
        ]
        bounds = [(0.0, S / (1.0 - mu)), (0.0, S / L_val), (0.0, S / L_val)]

        # Quick feasibility check: if m(r) >= mu and TV(r, r2) <= L, cost is 0!
        if float(r @ ys) >= mu and 0.5 * float(np.sum(np.abs(r - r2))) <= L_val + 1e-12:
            return 0.0, None

        if warm is not None:
            lam0, eta0, v0 = warm
            eta0 = min(max(eta0, 1e-6), 0.95 * S / L_val)
            lam0 = min(max(lam0, 1e-6), 0.95 * (S - eta0 * L_val) / (1.0 - mu))
            v0 = min(max(v0, 1e-6), 0.95 * (S - lam0 * (1.0 - mu) + eta0 * (1.0 - L_val)))
            res = minimize(dual_obj_grad_tv, [lam0, eta0, v0],
                           args=(ys, r, r2, float(n), float(n2), mu, L_val),
                           method='SLSQP', jac=True, bounds=bounds, constraints=cons,
                           options={'ftol': 1e-6, 'maxiter': 35})
            val, _ = dual_obj_grad_tv(res.x, ys, r, r2, float(n), float(n2), mu, L_val)
            if res.success and val < 1e11:
                return max(-val, 0.0), res.x

        best = -np.inf
        best_z = None
        for z0 in [
            [0.1 * S / (1.0 - mu), 0.1 * S, 0.5 * n2 + 0.1 * n],
            [0.4 * S / (1.0 - mu), 0.3 * S / L_val, 0.7 * n2 + 0.05 * n],
        ]:
            lam0, eta0, v0 = z0
            eta0 = min(max(eta0, 1e-6), 0.45 * S / L_val)
            lam0 = min(max(lam0, 1e-6), 0.45 * (S - eta0 * L_val) / (1.0 - mu))
            v0 = min(max(v0, 1e-6), 0.9 * (S - lam0 * (1.0 - mu) + eta0 * (1.0 - L_val)))
            res = minimize(dual_obj_grad_tv, [lam0, eta0, v0],
                           args=(ys, r, r2, float(n), float(n2), mu, L_val),
                           method='SLSQP', jac=True, bounds=bounds, constraints=cons,
                           options={'ftol': 1e-7, 'maxiter': 50})
            val, _ = dual_obj_grad_tv(res.x, ys, r, r2, float(n), float(n2), mu, L_val)
            if -val > best and val < 1e11:
                best = -val
                best_z = res.x
        return max(best, 0.0), best_z

    def solve(self, ys, r, r2, n, n2, delta, M, tol=2e-4):
        if self.is_definitely_empty(r, r2, n, n2, delta):
            self.prev_u = None
            return -np.inf
        if self.prev_M != M:
            self.prev_u = None
            self.prev_z = None
            self.prev_M = M

        lo, hi = 0.0, 1.0 - 1e-6
        warm = self.prev_z
        if self.prev_u is not None and 0.0 < self.prev_u < 1.0 - 1e-5:
            c_prev, z_prev = self.cost(ys, r, r2, n, n2, self.prev_u, warm=warm)
            if c_prev <= delta:
                lo = self.prev_u
                warm = z_prev
                step = 0.01
                while lo + step < 1.0 - 1e-6:
                    ch, zh = self.cost(ys, r, r2, n, n2, lo + step, warm=warm)
                    if ch > delta:
                        hi = lo + step
                        break
                    lo = lo + step
                    warm = zh
                    step *= 2.0
            else:
                hi = self.prev_u
                warm = z_prev
                step = 0.01
                found_lo = False
                while hi - step > 0.0:
                    cl, zl = self.cost(ys, r, r2, n, n2, hi - step, warm=warm)
                    if cl <= delta:
                        lo = hi - step
                        warm = zl
                        found_lo = True
                        break
                    hi = hi - step
                    warm = zl
                    step *= 2.0
                if not found_lo:
                    c0, z0 = self.cost(ys, r, r2, n, n2, 0.0, warm=warm)
                    if c0 > delta:
                        self.prev_u = None
                        self.prev_z = None
                        return -np.inf
                    lo, warm = 0.0, z0
        else:
            c0, z0 = self.cost(ys, r, r2, n, n2, 0.0)
            if c0 > delta:
                self.prev_u = None
                self.prev_z = None
                return -np.inf
            warm = z0

        while hi - lo > tol:
            mid = 0.5 * (lo + hi)
            cm, zm = self.cost(ys, r, r2, n, n2, mid, warm=warm)
            if cm <= delta:
                lo = mid
                warm = zm
            else:
                hi = mid
        self.prev_u = lo
        self.prev_z = warm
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
                c1, z1 = idx[1].cost(ys, cnt[1] / N[1], src_r[1], N[1], n2, u_mid, warm=idx[1].prev_z)
                if c1 > d:
                    c0, z0 = idx[0].cost(ys, cnt[0] / N[0], src_r[0], N[0], n2, u_mid, warm=idx[0].prev_z)
                    if c0 <= d:
                        a = 0
                        if rec is not None:
                            e2 = idx[1].cost(ys, cnt[1] / N[1], src_r[1], N[1], n2, 0.0)[0] > d
                            rec.append((False, bool(e2)))

            if a is None:
                U = np.array([idx[k].solve(ys, cnt[k] / N[k], src_r[k], N[k], n2, d, cur_M) for k in range(K)])
                if rec is not None:
                    rec.append((U[0] == -np.inf, U[1] == -np.inf))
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
    print(f"# elapsed {time.time()-t0:.1f}s", file=sys.stderr)
