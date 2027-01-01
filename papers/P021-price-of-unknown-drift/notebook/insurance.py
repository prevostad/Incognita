"""Insured learners against algorithms that combine learners (Figure fig:insurance of P021).

Usage: python3 insurance.py           -> insurance.txt, insurance_curves.txt and fig_insurance.pdf (about two minutes, 4 cores)
       python3 insurance.py --plot    -> the figure from insurance_curves.txt
The loops are in C (compiled by gcc in a temporary directory).

ARMS. K = 10 Bernoulli arms, T = 10^7. The base learner B always pulls arm 1.
  right: arm 1 has mean 0.5, the others 0.48.     wrong: moreover arm 2 has mean 0.7.
  Trust-and-Challenge (def:challenge) with the constants of the paper: thm:insurance covers it for
  h in [sqrt(K log T / T), 1]; we take h = m sqrt(K log T / T), m = 1, 4.
CONTEXTS. K = 4, 20 uniform contexts, a class G of 64 functions, T = 10^7. B always pulls arm 1.
  right: arm 1 is the best one in every context.   wrong: arm 1 is bad in every context.
  U is SquareCB (lem:squarecb), restarted at the rounds 1, 2, 4, ... of its own game.
  Trust-and-Compare (def:compare) with c = 96 K log #G + log T: thm:general-insurance and cor:insured-classes(ii)
  cover it for h in [2 sqrt(c/T), 1]; we take h = 2 m sqrt(c/T), m = 1, 4.
COMPETITORS, with the two base learners B and U (U = UCB for the arms, with the radius sqrt(1.5 log T / N)).
  CORRAL [ALNS17, Algorithm 1] with eta = sqrt(2/T); as in [DGP24, Appendix E.1], a base learner that plays is told
  the observed reward, without importance weight.
  D3RB [DGP24, Algorithm 1] with c = 1, d_min = 1 (their values) and delta = 0.05.
The output checks the two bounds of the theorems on the mean regrets.
"""
import ctypes
import math
import os
import subprocess
import sys
import tempfile
import time
from multiprocessing import Pool

import numpy as np

SEED = 20270103
T, RUNS, POINTS = 10_000_000, 24, 200
HERE = os.path.dirname(os.path.abspath(__file__))
K_ARMS = 10
K_CTX, NX, M_CLASS = 4, 20, 64
C_CTX = 96 * K_CTX * math.log(M_CLASS) + math.log(T)
H_ARMS = math.sqrt(K_ARMS * math.log(T) / T)
H_CTX = 2 * math.sqrt(C_CTX / T)
RULES = [("base", 0, 0), ("U", 1, 0), ("insured", 2, 1), ("insured", 2, 4), ("corral", 3, 0), ("d3rb", 4, 0)]

CODE = r"""
#include <math.h>
#include <stdint.h>
#include <string.h>
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline double unif(rng_t *r) {                                  /* xoshiro256+ */
  uint64_t *s = r->s, out = s[0] + s[3], t = s[1] << 17;
  s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rotl(s[3], 45);
  return (out >> 11) * 0x1.0p-53;
}
#define KM 16
#define GM 64
#define XM 32

/* ---------- learners ---------- */
typedef struct { int K; double lt, n[KM], s[KM], ind[KM]; int init; } ucb_t;
static void ucb_reset(ucb_t *u, int K, double T) { memset(u, 0, sizeof *u); u->K = K; u->lt = 1.5 * log(T); }
static inline int ucb_arm(ucb_t *u) {
  if (u->init < u->K) return u->init;
  int b = 0; for (int k = 1; k < u->K; k++) if (u->ind[k] > u->ind[b]) b = k; return b;
}
static inline void ucb_learn(ucb_t *u, int k, double y) {
  if (u->init < u->K) u->init++;
  u->n[k] += 1; u->s[k] += y; u->ind[k] = u->s[k] / u->n[k] + sqrt(u->lt / u->n[k]);
}

typedef struct { int K, X, M; const double *g; double L[GM]; double gam; int64_t t, end; } sq_t;
static void sq_reset(sq_t *q, int K, int X, int M, const double *g) {
  memset(q, 0, sizeof *q); q->K = K; q->X = X; q->M = M; q->g = g; q->t = 0; q->end = 1;
  q->gam = sqrt(2.0 * K * 1 / log(M));
}
static inline int sq_arm(sq_t *q, int x, rng_t *r) {
  double p[KM] = {0}, w, tot = 0, lo = 1e300;
  for (int i = 0; i < q->M; i++) if (q->L[i] < lo) lo = q->L[i];
  for (int i = 0; i < q->M; i++) {
    double d = 0.5 * (q->L[i] - lo);
    if (d > 60) continue;
    w = exp(-d); tot += w;
    const double *row = q->g + (size_t)(i * q->X + x) * q->K;
    for (int k = 0; k < q->K; k++) p[k] += w * row[k];
  }
  int b = 0; for (int k = 1; k < q->K; k++) if (p[k] > p[b]) b = k;
  double u = unif(r), top = p[b] / tot;
  for (int k = 0; k < q->K; k++) if (k != b) { u -= 1 / (q->K + q->gam * (top - p[k] / tot)); if (u < 0) return k; }
  return b;
}
static inline void sq_learn(sq_t *q, int x, int k, double y) {
  for (int i = 0; i < q->M; i++) { double d = q->g[(size_t)(i * q->X + x) * q->K + k] - y; q->L[i] += d * d; }
  if (++q->t == q->end) {                                              /* next block: length 2^i, starts at the round 2^i */
    memset(q->L, 0, sizeof q->L); q->end = 2 * q->end; q->gam = sqrt(2.0 * q->K * (q->end - q->t) / log(q->M));
  }
}

/* ---------- masters over two learners ---------- */
typedef struct { double p[2], pb[2], rho[2], eta[2], gamma, beta; } cor_t;
static void cor_reset(cor_t *c, double T) {
  for (int i = 0; i < 2; i++) { c->p[i] = c->pb[i] = 0.5; c->rho[i] = 4; c->eta[i] = sqrt(2 / T); }
  c->gamma = 1 / T; c->beta = exp(1 / log(T));
}
static inline void cor_learn(cor_t *c, int i, double y) {
  double l[2] = {0, 0}; l[i] = (1 - y) / c->pb[i];
  double lo = 0, hi = l[i], lam = 0;                                   /* sum of the new probabilities increases with lam */
  for (int it = 0; it < 60 && hi - lo > 1e-15 * (1 + hi); it++) {
    lam = (lo + hi) / 2;
    double s = 0; for (int j = 0; j < 2; j++) s += 1 / (1 / c->p[j] + c->eta[j] * (l[j] - lam));
    if (s < 1) lo = lam; else hi = lam;
  }
  for (int j = 0; j < 2; j++) c->p[j] = 1 / (1 / c->p[j] + c->eta[j] * (l[j] - lam));
  double s = c->p[0] + c->p[1];
  for (int j = 0; j < 2; j++) {
    c->p[j] /= s; c->pb[j] = (1 - c->gamma) * c->p[j] + c->gamma / 2;
    if (1 / c->pb[j] > c->rho[j]) { c->rho[j] = 2 / c->pb[j]; c->eta[j] *= c->beta; }
  }
}
typedef struct { double n[2], u[2], d[2], phi[2]; } bal_t;
static void bal_reset(bal_t *b) { for (int i = 0; i < 2; i++) { b->n[i] = b->u[i] = 0; b->d[i] = b->phi[i] = 1; } }
static inline double width(double n) { double v = log(2 * fmax(log(n), 1) / 0.05); return sqrt(v / n); }
static inline void bal_learn(bal_t *b, int i, double y) {
  b->n[i] += 1; b->u[i] += y;
  if (b->n[0] > 0 && b->n[1] > 0) {
    double best = -1e300;
    for (int j = 0; j < 2; j++) best = fmax(best, b->u[j] / b->n[j] - width(b->n[j]));
    if (b->u[i] / b->n[i] + b->d[i] / sqrt(b->n[i]) + width(b->n[i]) < best) b->d[i] *= 2;
  }
  b->phi[i] = b->d[i] * sqrt(b->n[i]);
}

/* ---------- games. rule: 0 base, 1 U, 2 insured, 3 CORRAL, 4 D3RB. curve: regret at the times T j / P ---------- */
#define REC while (t >= next) { curve[j++] = reg; next = (int64_t)((double)T * (j + 1) / P); if (j >= P) next = T + 1; }

int64_t arms(int rule, int K, int64_t T, const double *mu, double h, uint64_t *seed, int P, double *curve) {
  rng_t r; memcpy(r.s, seed, 32); for (int i = 0; i < 20; i++) unif(&r);
  double best = 0, reg = 0; for (int k = 0; k < K; k++) best = fmax(best, mu[k]);
  int64_t t = 0, next = T / P, stop = T; int j = 0;
  ucb_t u; ucb_reset(&u, K, (double)T);
  cor_t c; cor_reset(&c, (double)T); bal_t b; bal_reset(&b);
#define PULL(k) double y = unif(&r) < mu[k]; reg += best - mu[k]; t++;
  if (rule == 2) {
    double spent = 0, budget = 5 * h * T, eps = sqrt(K * log((double)T) / T) / h;
    for (int k = 0; k < K; k++) { PULL(k) ucb_learn(&u, k, y); REC }
    while (t < T) {
      int top = ucb_arm(&u);
      if (spent > budget) { if (stop == T) stop = t; PULL(top) ucb_learn(&u, top, y); REC continue; }
      double e = u.ind[top] - u.ind[0] - h;
      { PULL(0) ucb_learn(&u, 0, y); REC }
      if (e > 0) { spent += e; if (t < T && unif(&r) < eps) { PULL(top) ucb_learn(&u, top, y); REC } }
    }
    return stop;
  }
  while (t < T) {
    int i = rule == 0 ? 0 : rule == 1 ? 1 : rule == 3 ? (unif(&r) >= c.pb[0]) : (b.phi[1] < b.phi[0]);
    int k = i ? ucb_arm(&u) : 0;
    PULL(k)
    if (i) ucb_learn(&u, k, y);
    if (rule == 3) cor_learn(&c, i, y);
    if (rule == 4) bal_learn(&b, i, y);
    REC
  }
  return stop;
}

int64_t contexts(int rule, int K, int X, int M, int64_t T, const double *g, int truth, double h, double cx,
                 uint64_t *seed, int P, double *curve) {
  rng_t r; memcpy(r.s, seed, 32); for (int i = 0; i < 20; i++) unif(&r);
  const double *m = g + (size_t)truth * X * K;
  double best[XM], reg = 0, psi = 0, eps = rule == 2 ? cx / (h * h * T) : 0;
  for (int x = 0; x < X; x++) { best[x] = 0; for (int k = 0; k < K; k++) best[x] = fmax(best[x], m[x * K + k]); }
  int64_t t = 0, next = T / P, stop = T; int j = 0;
  sq_t q; sq_reset(&q, K, X, M, g);
  cor_t c; cor_reset(&c, (double)T); bal_t b; bal_reset(&b);
  while (t < T) {
    int x = (int)(unif(&r) * X), i;
    if (rule == 2) i = stop < T || unif(&r) < eps;
    else i = rule == 0 ? 0 : rule == 1 ? 1 : rule == 3 ? (unif(&r) >= c.pb[0]) : (b.phi[1] < b.phi[0]);
    int k = i ? sq_arm(&q, x, &r) : 0;
    double y = unif(&r) < m[x * K + k];
    reg += best[x] - m[x * K + k]; t++;
    if (i) sq_learn(&q, x, k, y);
    if (rule == 2 && stop == T) {
      psi += i ? y / eps : -y / (1 - eps);
      if (psi > 3 * h * T) { stop = t; sq_reset(&q, K, X, M, g); }
    }
    if (rule == 3) cor_learn(&c, i, y);
    if (rule == 4) bal_learn(&b, i, y);
    REC
  }
  return stop;
}
"""
LIB = None


def library():
    """Compile once per process."""
    global LIB
    if LIB is None:
        d = tempfile.mkdtemp()
        src, so = os.path.join(d, "ins.c"), os.path.join(d, "ins.so")
        with open(src, "w") as f:
            f.write(CODE)
        subprocess.run(["gcc", "-O3", "-march=native", "-shared", "-fPIC", "-o", so, src, "-lm"], check=True)
        LIB = ctypes.CDLL(so)
        LIB.arms.restype = LIB.contexts.restype = ctypes.c_int64
    return LIB


def arms_means(wrong):
    mu = np.full(K_ARMS, 0.48)
    mu[0] = 0.5
    if wrong:
        mu[1] = 0.7
    return mu


def function_class():
    rng = np.random.default_rng(SEED)
    g = rng.uniform(0.1, 0.9, size=(M_CLASS, NX, K_CTX))
    g[0, :, 0] = 0.7
    g[0, :, 1:] = rng.uniform(0.2, 0.68, size=(NX, K_CTX - 1))          # arm 1 is the best one everywhere
    g[1, :, 0] = 0.2                                                     # arm 1 is bad everywhere
    g[1, :, 1:] = rng.uniform(0.3, 0.8, size=(NX, K_CTX - 1))
    return g


def one(job):
    problem, wrong, r, run = job
    _, rule, m = RULES[r]
    lib = library()
    seed = np.random.SeedSequence([SEED, problem == "arms", wrong, r, run]).generate_state(4, np.uint64)
    curve = np.zeros(POINTS)
    dp = ctypes.POINTER(ctypes.c_double)
    s = seed.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64))
    if problem == "arms":
        mu = arms_means(wrong)
        stop = lib.arms(rule, K_ARMS, ctypes.c_int64(T), mu.ctypes.data_as(dp), ctypes.c_double(m * H_ARMS), s, POINTS, curve.ctypes.data_as(dp))
    else:
        g = function_class()
        stop = lib.contexts(rule, K_CTX, NX, M_CLASS, ctypes.c_int64(T), g.ctypes.data_as(dp), int(wrong), ctypes.c_double(m * H_CTX),
                            ctypes.c_double(C_CTX), s, POINTS, curve.ctypes.data_as(dp))
    return curve, stop


def simulate():
    t0 = time.time()
    keys = [(p, w, r) for p in ("arms", "contexts") for w in (0, 1) for r in range(len(RULES))]
    jobs = [(*k, run) for k in keys for run in range(RUNS)]
    with Pool(4) as pool:
        out = pool.map(one, jobs, chunksize=1)
    curves = np.array([o[0] for o in out]).reshape(len(keys), RUNS, POINTS)
    stops = np.array([o[1] for o in out]).reshape(len(keys), RUNS)
    mean, err = curves.mean(1), 2 * curves.std(1, ddof=1) / math.sqrt(RUNS)
    with open(os.path.join(HERE, "insurance_curves.txt"), "w") as f:
        f.write(f"# problem wrong learner m | mean regret at T j/{POINTS}, j = 5, 10, ... | two standard errors\n")
        for i, (p, w, r) in enumerate(keys):
            sel = slice(4, None, 5)
            f.write(f"{p} {w} {RULES[r][0]} {RULES[r][2]} | " + " ".join("%.4g" % v for v in mean[i, sel]) + " | "
                    + " ".join("%.2g" % v for v in err[i, sel]) + "\n")
    with open(os.path.join(HERE, "insurance.txt"), "w") as f:
        def say(s):
            print(s, flush=True)
            f.write(s + "\n")
        say(f"T={T}, {RUNS} runs, seed {SEED}. Regret at T (two standard errors).")
        for p, cx, h0 in (("arms", K_ARMS * math.log(T), H_ARMS), ("contexts", C_CTX, H_CTX)):
            say(f"{p}: least h {h0:.4f}" + (f", c={C_CTX:.1f}" if p == "contexts" else f", K log T={cx:.1f}"))
            for w in (0, 1):
                say("  trust " + ("wrong" if w else "right"))
                base = mean[keys.index((p, w, 0)), -1]
                for r, (name, _, m) in enumerate(RULES):
                    i = keys.index((p, w, r))
                    line = f"    {name:8s}" + (f"m={m} h={m*h0:.4f}" if m else " " * 12) + f" {mean[i,-1]:10.0f} ({err[i,-1]:6.0f})"
                    if m:
                        h = m * h0
                        a, c = (17, 15) if p == "arms" else (4, 6)
                        b1 = base + a * cx / h * max(1, base / math.sqrt(cx * T))
                        ok = mean[i, -1] <= b1 and mean[i, -1] <= c * h * T
                        line += (f"   bounds {b1:10.0f} and {c*h*T:10.0f}  ok={ok}   base learner stopped in {np.mean(stops[i] < T):.2f}"
                                 f" of the runs, mean stop {stops[i].mean():.0f}")
                    say(line)
    print(f"simulation: {time.time() - t0:.0f} s")


def plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 8, "axes.spines.top": False, "axes.spines.right": False,
                         "axes.edgecolor": "#898781", "xtick.color": "#52514e", "ytick.color": "#52514e",
                         "axes.grid": True, "grid.color": "#e1e0d9", "grid.linewidth": .5, "pdf.fonttype": 42,
                         "legend.frameon": False, "axes.axisbelow": True})
    data = {}
    for line in open(os.path.join(HERE, "insurance_curves.txt")):
        if line.startswith("#"):
            continue
        head, a, b = line.split("|")
        p, w, name, m = head.split()
        data[p, int(w), name, int(m)] = np.array(a.split(), float), np.array(b.split(), float)
    style = {("base", 0): ("#52514e", ":", "base learner alone"), ("U", 0): ("#eb6834", "-", "learner with a known worst case"),
             ("insured", 1): ("#0e3d7e", "-", "insured, least $h$"), ("insured", 4): ("#4a90e2", "--", "insured, $4\\times$ least $h$"),
             ("corral", 0): ("#008300", "-.", "CORRAL"), ("d3rb", 0): ("#e87ba4", (0, (5, 1, 1, 1)), "D$^3$RB")}
    fig, ax = plt.subplots(1, 4, figsize=(7.0, 2.35))
    titles = [("arms", 0, "arms, trust right"), ("arms", 1, "arms, trust wrong"), ("contexts", 0, "contexts, trust right"), ("contexts", 1, "contexts, trust wrong")]
    for a, (p, w, title) in zip(ax, titles):
        for key, (co, ls, lab) in style.items():
            y, e = data[(p, w) + key]
            x = np.arange(1, len(y) + 1) / len(y) * 10
            a.plot(x, y, color=co, ls=ls, lw=1.4, label=lab)
            a.fill_between(x, y - e, y + e, color=co, alpha=.2, lw=0)
        a.set_title(title, fontsize=8, loc="left")
        a.set_xlabel("round $t$ ($\\times10^6$)")
        if w:
            a.set_yscale("log")
        else:
            a.set_ylim(bottom=-150)
            a.yaxis.set_major_formatter(lambda v, _: "%g" % v)
    ax[0].set_ylabel("regret")
    h, l = ax[0].get_legend_handles_labels()
    fig.legend(h, l, loc="lower center", ncol=3, fontsize=7.5)
    fig.tight_layout(rect=(0, .15, 1, 1), w_pad=.6)
    fig.savefig(os.path.join(HERE, "fig_insurance.pdf"))


if __name__ == "__main__":
    if "--plot" not in sys.argv:
        simulate()
    plot()
