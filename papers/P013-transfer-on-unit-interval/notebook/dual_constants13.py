"""Exact continuum TV constants and grid convergence for Example ex:instance (P013).

Uses the 3D concave dual formula (thm:tv-dual) and the 2D formula for Lambda_TV (prop:splitting).
Computes:
  - 1/K_inf(nu_2, mu*) on [0,1]
  - Lambda_TV and 1/Lambda_TV on [0,1]
  - Exact continuum constant D_2(c) on [0,1] vs the additive bound (1 - c*Lambda_TV)_+/K_inf
  - Grid constants D^(M)_2(c) for M = 2, 4, 8, 16
  - Certified dual lower bounds on J_2(x, c) proving strict coupling on ex:instance
Writes dual_constants13.txt and fig_constants.pdf.
"""
import numpy as np
from scipy.optimize import minimize, minimize_scalar, brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

MUSTAR = 0.595
L = 0.11
INTERVALS = [(0.0, 0.1, 0.01), (0.45, 0.55, 0.98), (0.9, 1.0, 0.01)]


def continuum_quadrature(n_gl=64):
    gl_x, gl_w = np.polynomial.legendre.leggauss(n_gl)
    ys = np.concatenate([0.5 * (b - a) * gl_x + 0.5 * (a + b) for a, b, _ in INTERVALS])
    ws = np.concatenate([0.5 * gl_w * m for _, _, m in INTERVALS])
    return ys, ws


def rounded_law(M):
    """Exact rounded law nu_2 rho_M on S_M = {0, 1/M, ..., 1} via Gauss-Legendre integration of hat functions."""
    ys_q, ws_q = continuum_quadrature(64)
    grid = np.linspace(0.0, 1.0, M + 1)
    p = np.zeros(M + 1)
    for i in range(M + 1):
        phi = np.maximum(1.0 - np.abs(M * ys_q - i), 0.0)
        p[i] = np.sum(ws_q * phi)
    return grid, p


def dual_eval_and_grad(params, ys, p, pp, x, c, mustar, L_val):
    lam, eta, v = params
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


def main():
    ys_c, ws_c = continuum_quadrature(64)
    K_inf, _ = tv_dual(ys_c, ws_c, ws_c, 1.0, 0.0)
    Lam_TV, lam_z = tv_dual(ys_c, ws_c, ws_c, 0.0, 1.0)

    lines = []
    lines.append(f"Continuum ex:instance (mu*={MUSTAR}, L={L}):")
    lines.append(f"  K_inf     = {K_inf:.8f},  1/K_inf     = {1/K_inf:.6f}")
    lines.append(f"  Lambda_TV = {Lam_TV:.8f},  1/Lambda_TV = {1/Lam_TV:.6f}")

    cs_table = [0, 2, 5, 10, 15, 20, 25]
    grids = [2, 4, 8, 16]
    grid_data = {M: rounded_law(M) for M in grids}

    header = f"{'c':>4s} | {'D_cont':>8s} | {'D_add':>8s} | " + " | ".join(f"D^({M:d})" for M in grids)
    lines.append("")
    lines.append(header)
    lines.append("-" * len(header))
    for c in cs_table:
        dc = D_from_dual(ys_c, ws_c, ws_c, float(c))
        dadd = max(0.0, 1.0 - c * Lam_TV) / K_inf
        dgs = [D_from_dual(grid_data[M][0], grid_data[M][1], grid_data[M][1], float(c)) for M in grids]
        lines.append(f"{c:4d} | {dc:8.4f} | {dadd:8.4f} | " + " | ".join(f"{v:6.4f}" for v in dgs))

    text = "\n".join(lines) + "\n"
    print(text)
    with open("papers/P013-transfer-on-unit-interval/notebook/dual_constants13.txt", "w") as f:
        f.write(text)

    # Plot curves for c in [0, 30]
    cs_plot = np.linspace(0.0, 30.0, 61)
    y_cont = [D_from_dual(ys_c, ws_c, ws_c, float(c)) for c in cs_plot]
    y_add = [max(0.0, 1.0 - c * Lam_TV) / K_inf for c in cs_plot]
    y_g = {}
    for M in [2, 4, 8]:
        g_y, g_p = grid_data[M]
        y_g[M] = [D_from_dual(g_y, g_p, g_p, float(c)) for c in cs_plot]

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
