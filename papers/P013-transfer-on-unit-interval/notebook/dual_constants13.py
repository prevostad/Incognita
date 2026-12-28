"""Exact continuum TV constants and grid convergence for Example ex:instance (P013).

Uses the 3D concave dual formula (thm:tv-dual) and the 2D formula for Lambda_TV (prop:splitting).
Computes:
  - 1/K_inf(nu_2, mu*) on [0,1]
  - Lambda_TV and 1/Lambda_TV on [0,1]
  - Exact continuum constant D_2(c) on [0,1] vs the additive bound (1 - c*Lambda_TV)_+/K_inf
  - Grid constants D^(M)_2(c) for M = 2, 4, 8, 16
Version 2 (erratum E1): the masses of the rounded laws are exact, and the quadrature on [0,1] is split
at the kinks of the integrand (version 1 used one Gauss-Legendre rule across them, which moved the last
digit of four constants). Lambda_TV is also computed by prop:splitting(a) with exact integrals.
Usage, from the root of the repository (4 processes):
  python3 papers/P013-transfer-on-unit-interval/notebook/dual_constants13.py
Writes dual_constants13.txt and fig_constants.pdf.
"""
from multiprocessing import Pool
import numpy as np
from scipy.optimize import minimize, minimize_scalar, brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

MUSTAR = 0.595
L = 0.11
INTERVALS = [(0.0, 0.1, 0.01), (0.45, 0.55, 0.98), (0.9, 1.0, 0.01)]


GL_X, GL_W = np.polynomial.legendre.leggauss(40)


def continuum_quadrature(breaks=()):
    """Gauss-Legendre nodes and weights for nu_2, each density interval split at the points of breaks."""
    ys, ws = [], []
    for a, b, m in INTERVALS:
        cuts = [a] + sorted(t for t in breaks if a < t < b) + [b]
        for lo, hi in zip(cuts[:-1], cuts[1:]):
            ys.append(0.5 * (hi - lo) * GL_X + 0.5 * (lo + hi))
            ws.append(0.5 * GL_W * (hi - lo) / (b - a) * m)
    return np.concatenate(ys), np.concatenate(ws)


def kinks(params, x, c, mustar, L_val):
    """The two points y where the integrand of thm:tv-dual changes regime when p = p' (nu_2 = nu'_2)."""
    lam, eta, v = params
    if c == 0.0 or lam <= 1e-14:
        return ()
    u = x + c - v - eta * L_val
    return (mustar + (u + eta - (v - eta) * x / c) / lam, mustar + (u - v * x / c) / lam)


def rounded_law(M):
    """Exact rounded law nu_2 rho_M on S_M = {0, 1/M, ..., 1}: closed-form integrals of the hat functions."""
    def H(z):  # primitive of s -> max(1 - |s|, 0), from -1
        z = np.clip(z, -1.0, 1.0)
        return np.where(z <= 0, 0.5 * (1 + z) ** 2, 0.5 + z - 0.5 * z ** 2)
    i = np.arange(M + 1)
    p = sum(m / (b - a) * (H(M * b - i) - H(M * a - i)) / M for a, b, m in INTERVALS)
    return i / M, p


def dual_eval_and_grad(params, ys, p, pp, x, c, mustar, L_val):
    """Minus the dual objective and its gradient; ys = None stands for the continuous law nu_2 = nu'_2."""
    lam, eta, v = params
    if ys is None:
        ys, p = continuum_quadrature(kinks(params, x, c, mustar, L_val))
        pp = p
    S = x + c
    u = S - v - eta * L_val
    A1 = u - lam * (1.0 - mustar)
    if lam < -1e-14 or eta < -1e-14 or v < -1e-14 or A1 + eta < -1e-14 or A1 + v < -1e-14:
        return 1e12, np.zeros(3)

    xp = x * p
    cpp = c * pp
    tot = xp + cpp
    mask = tot > 0
    if not np.any(mask):
        return 0.0, np.zeros(3)

    xp_m = xp[mask]
    cpp_m = cpp[mask]
    A_m = u - lam * (ys[mask] - mustar)
    y_m = ys[mask]
    tot_m = tot[mask]

    r1 = (v > eta) & ((v - eta) * xp_m > (A_m + eta) * cpp_m)
    r2 = (A_m > 0) & (v * xp_m < A_m * cpp_m)
    r3 = ~(r1 | r2)

    w1 = np.empty_like(A_m)
    w2 = np.empty_like(A_m)
    if np.any(r1):
        w1[r1] = A_m[r1] + eta
        w2[r1] = v - eta
    if np.any(r2):
        w1[r2] = A_m[r2]
        w2[r2] = v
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
        val += np.sum(xp_m[pos1] * np.log(w1[pos1] / x))
    if np.any(pos2):
        val += np.sum(cpp_m[pos2] * np.log(w2[pos2] / c))

    dlam = deta = dv = 0.0
    if np.any(r1):
        q1 = np.where(xp_m[r1] > 0, xp_m[r1] / w1[r1], 0.0)
        q2 = np.where(cpp_m[r1] > 0, cpp_m[r1] / w2[r1], 0.0)
        dlam += -np.sum(q1 * (y_m[r1] - mustar))
        deta += np.sum(q1 * (1.0 - L_val)) - np.sum(q2)
        dv += -np.sum(q1) + np.sum(q2)
    if np.any(r2):
        q1 = np.where(xp_m[r2] > 0, xp_m[r2] / w1[r2], 0.0)
        q2 = np.where(cpp_m[r2] > 0, cpp_m[r2] / w2[r2], 0.0)
        dlam += -np.sum(q1 * (y_m[r2] - mustar))
        deta += -L_val * np.sum(q1)
        dv += -np.sum(q1) + np.sum(q2)
    if np.any(r3):
        s3 = tot_m[r3] / (A_m[r3] + v)
        dlam += -np.sum(s3 * (y_m[r3] - mustar))
        deta += -L_val * np.sum(s3)
    return -val, -np.array([dlam, deta, dv])


def tv_dual(ys, p, pp, x, c, mustar=MUSTAR, L_val=L):
    S = x + c
    cons = [
        {'type': 'ineq', 'fun': lambda z: S - z[2] + z[1] * (1.0 - L_val) - z[0] * (1.0 - mustar),
         'jac': lambda z: np.array([-(1.0 - mustar), 1.0 - L_val, -1.0])},
        {'type': 'ineq', 'fun': lambda z: S - z[1] * L_val - z[0] * (1.0 - mustar),
         'jac': lambda z: np.array([-(1.0 - mustar), -L_val, 0.0])},
    ]
    bounds = [(0.0, S / (1.0 - mustar)), (0.0, S / L_val), (0.0, S / L_val)]
    best = -np.inf
    best_z = None
    inits = [
        [0.1 * S / (1 - mustar), 0.1 * S, 0.5 * c + 0.1 * x],
        [0.5 * S / (1 - mustar), 0.5 * S, 0.5 * c + 0.1 * x],
        [0.8 * S / (1 - mustar), 0.2 * S / L_val, 0.8 * c + 0.05 * x],
        [0.3 * S / (1 - mustar), 0.7 * S / L_val, 0.3 * c + 0.05 * x],
    ]
    for z0 in inits:
        lam0, eta0, v0 = z0
        eta0 = min(max(eta0, 1e-4), 0.4 * S / L_val)
        lam0 = min(max(lam0, 1e-4), 0.4 * (S - eta0 * L_val) / (1.0 - mustar))
        v0 = min(max(v0, 1e-4), 0.8 * (S - lam0 * (1.0 - mustar) + eta0 * (1.0 - L_val)))
        res = minimize(dual_eval_and_grad, [lam0, eta0, v0],
                       args=(ys, p, pp, x, c, mustar, L_val),
                       method='SLSQP', jac=True, bounds=bounds, constraints=cons,
                       options={'ftol': 1e-14, 'maxiter': 400})
        val, _ = dual_eval_and_grad(res.x, ys, p, pp, x, c, mustar, L_val)
        if -val > best and val < 1e11:
            best = -val
            best_z = res.x
    return best, best_z


def D_from_dual(ys, p, pp, c, mustar=MUSTAR, L_val=L):
    if c == 0.0:
        K, _ = tv_dual(ys, p, pp, 1.0, 0.0, mustar, L_val)
        return 1.0 / K
    J0, _ = tv_dual(ys, p, pp, 1e-9, c, mustar, L_val)
    if J0 >= 1.0:
        return 0.0
    hi = 1.0 / tv_dual(ys, p, pp, 1.0, 0.0, mustar, L_val)[0]
    return brentq(lambda x: tv_dual(ys, p, pp, x, c, mustar, L_val)[0] - 1.0, 1e-9, hi + 0.1, xtol=1e-9)


def lam_tv_formula():
    """Lambda_TV by the formula of prop:splitting(a), with exact integrals of the logarithm:
    sup over t of max over lam of the integral of log(1 - lam (max(y, t) - mu_t)), mu_t = mu* - (1 - t) L."""
    def log_int(lo, hi, lam, m):  # integral over [lo, hi] of log(1 - lam (y - m))
        F = lambda y: -((1 - lam * (y - m)) * np.log(1 - lam * (y - m)) - (1 - lam * (y - m))) / lam
        return F(hi) - F(lo)

    def value(t, lam):
        m = MUSTAR - (1 - t) * L
        tot = 0.0
        for a, b, w in INTERVALS:
            s = min(max(t, a), b)
            tot += w / (b - a) * ((s - a) * np.log(1 - lam * (t - m)) + (log_int(s, b, lam, m) if s < b else 0.0))
        return tot

    def best(t):
        m = MUSTAR - (1 - t) * L
        r = minimize_scalar(lambda lam: -value(t, lam), bounds=(1e-6, (1 - 1e-12) / (1 - m)), method="bounded",
                            options={"xatol": 1e-11})
        return -r.fun
    ts = np.linspace(0.0, 0.99, 100)
    t0 = ts[np.argmax([best(t) for t in ts])]
    r = minimize_scalar(lambda t: -best(t), bounds=(t0 - 0.01, t0 + 0.01), method="bounded", options={"xatol": 1e-9})
    return -r.fun, r.x


GRIDS = [2, 4, 8, 16]


def D_all(c):
    """[D_2(c), D^(2)_2(c), D^(4)_2(c), D^(8)_2(c), D^(16)_2(c)]"""
    return [D_from_dual(None, None, None, c)] + [D_from_dual(y, p, p, c) for y, p in map(rounded_law, GRIDS)]


def main():
    K_inf, _ = tv_dual(None, None, None, 1.0, 0.0)
    Lam_TV, _ = tv_dual(None, None, None, 0.0, 1.0)
    Lam_f, t_f = lam_tv_formula()

    lines = []
    lines.append(f"Continuum ex:instance (mu*={MUSTAR}, L={L}):")
    lines.append(f"  K_inf     = {K_inf:.8f},  1/K_inf     = {1/K_inf:.6f}")
    lines.append(f"  Lambda_TV = {Lam_TV:.8f},  1/Lambda_TV = {1/Lam_TV:.6f}")
    lines.append(f"  Lambda_TV by prop:splitting(a), exact integrals: {Lam_f:.8f} at t = {t_f:.5f}")

    cs_table = [0.0, 2.0, 5.0, 10.0, 15.0, 20.0, 25.0]
    cs_plot = np.linspace(0.0, 30.0, 61)
    with Pool(4) as pool:
        table = pool.map(D_all, cs_table, chunksize=1)
        curves = np.array(pool.map(D_all, [float(c) for c in cs_plot], chunksize=1))

    header = f"{'c':>4s} | {'D_cont':>8s} | {'D_add':>8s} | " + " | ".join(f"D^({M:d})" for M in GRIDS)
    lines.append("")
    lines.append(header)
    lines.append("-" * len(header))
    for c, row in zip(cs_table, table):
        dadd = max(0.0, 1.0 - c * Lam_TV) / K_inf
        lines.append(f"{c:4.0f} | {row[0]:8.4f} | {dadd:8.4f} | " + " | ".join(f"{v:6.4f}" for v in row[1:]))

    text = "\n".join(lines) + "\n"
    print(text)
    with open("papers/P013-transfer-on-unit-interval/notebook/dual_constants13.txt", "w") as f:
        f.write(text)

    # Plot curves for c in [0, 30]
    y_cont = curves[:, 0]
    y_add = [max(0.0, 1.0 - c * Lam_TV) / K_inf for c in cs_plot]
    y_g = {M: curves[:, 1 + j] for j, M in enumerate(GRIDS)}

    fig, ax = plt.subplots(figsize=(6.4, 3.8))
    ax.axhline(1.0 / K_inf, color="#666666", ls="--", lw=1.2,
               label=r"KL-UCB / KL-UCB-Transfer ($1/\mathcal{K}_{\inf}\approx 5.28$)")
    ax.plot(cs_plot, y_g[2], color="#d17a00", lw=1.4, ls="-.", label=r"Fixed grid $D^{(2)}_2(c)$")
    ax.plot(cs_plot, y_g[4], color="#8c564b", lw=1.4, ls=(0, (3, 1, 1, 1)), label=r"Fixed grid $D^{(4)}_2(c)$")
    ax.plot(cs_plot, y_g[8], color="#1b6ca8", lw=1.4, ls="-", alpha=0.85, label=r"Fixed grid $D^{(8)}_2(c)$")
    ax.plot(cs_plot, y_add, color="#c0392b", lw=1.5, ls=":",
            label=r"Additive bound $(1 - c\Lambda_{\mathrm{TV}})_+/\mathcal{K}_{\inf}$")
    ax.plot(cs_plot, y_cont, color="#1a7f37", lw=2.2, label=r"Continuum TV constant $D_2(c)$")
    ax.set_xlabel(r"Source ratio $c = \lim_T N'_2(T)/\log T$")
    ax.set_ylabel(r"First-order pull constant")
    ax.set_xlim(0, 30)
    ax.set_ylim(-0.15, 8.1)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.legend(fontsize=7.8, frameon=True, facecolor="white", framealpha=0.92, edgecolor="none", loc="upper right")
    fig.tight_layout()
    fig.savefig("papers/P013-transfer-on-unit-interval/notebook/fig_constants.pdf")
    print("Saved fig_constants.pdf")


if __name__ == "__main__":
    main()
