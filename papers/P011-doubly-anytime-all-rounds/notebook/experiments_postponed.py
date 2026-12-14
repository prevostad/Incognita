"""Numerical experiments of P011: HY and its postponements Pi^(y), Pi^(infinity) at all rounds.

Not refereed: a script of the notebook of P011. On two exact grids (t_1 = 8, t_{l+1} = ceil(t_l^x),
x = 1.5 and x = 1.3) and the Bernoulli instance (0.8, 0.5), it simulates HY of P000 (default
parameters, the class HY of papers/P000-hy-unknown-imposed-grid/notebook/experiments.py, imported
unchanged) up to the horizon 3e7, and computes from the HY path the counts of the postponed learners
Pi^(y) (y = x^2/(x + eta), eta = 0.1, 0.3) and Pi^(infinity) (Definition C.4 of the paper, K = 2),
through the coupling of Lemma C.5 (the virtual history of the postponed learner is HY's history on
the thinned grid, which here is the grid itself). Writes notebook/fig2_postponed.pdf,
notebook/results/postponed.csv and notebook/results/postponed_log.txt.

Event simulation. A per-round loop to 3e7 rounds is too slow. Between two batch ends HY is
deterministic, and it pulls one arm for long runs of rounds; the script simulates each run by
events, reproducing exactly the decision rule of HY.act (P000) with the state computed by P000's
HY.end_batch (called with arrays of shape (1, K)): the length of each run of pulls of one arm is
found by exponential + binary search on the exact floating-point expressions of HY.act. Rewards are
drawn at each batch end, per arm, as Binomial(new pulls, mean) from a per-run generator; the script
first checks, on a horizon of 2e5, that the event simulation and P000's per-round HY (fed with the
same reward draws) give the same pull sequence of the sub-optimal arm.

The actions of HY inside a batch do not depend on the rewards of that batch; the windows of the
postponed learners that are not finished at the horizon are evaluated with HY's actions continued
(without rewards) to the end of the window.

Panel (c): HY alone on a grid built against HY by the stage rule of Lemma B.5 (delta = 0.1): the
end 40021 of the x = 1.5 grid is replaced by the round u in (1170, 40021] with
log u / log 1170 >= (1 - delta) x^2/(x + delta) minimising f(u)/log u (f: HY's mean count of a on
grid (a), from the runs of panel (a)), then t_{l+1} = ceil(t_l^1.5); HY is re-simulated on it.

Reproduce (about 80 s on 4 cores, 70 s of which are the per-round validation):
    python3 -I experiments_postponed.py              # numpy and matplotlib only
    python3 -I experiments_postponed.py --test R     # R runs, no validation (quick test)
    python3 -I experiments_postponed.py --validate H # validation only, horizon H
"""

import csv
import importlib.util
import math
import multiprocessing as mp
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
P000 = os.path.join(HERE, "..", "..", "P000-hy-unknown-imposed-grid", "notebook", "experiments.py")
spec = importlib.util.spec_from_file_location("p000_experiments", P000)
p0 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p0)

SEED = 20261214
R = 200
SKIP_VALIDATION = False
if len(sys.argv) > 2 and sys.argv[1] == "--test":              # --test R: R runs, no validation
    R, SKIP_VALIDATION = int(sys.argv[2]), True
HORIZON = 30_000_000
MEANS = [0.8, 0.5]           # arm with mean 0.5 is the sub-optimal arm a
ETAS = [0.1, 0.3]
T1 = 8
K = 2
VAL_HORIZON = 200_000
VAL_RUNS = 20
VAL_HORIZON_PACED = 4_500_000  # beyond s_5 ~ 3.6e6: the paced phase of the batch (40021, 8006301]
RESULTS = os.path.join(HERE, "results")
ATOMS, PROBS = p0.bernoulli(MEANS)
KINF = p0.kl_bern(np.array(MEANS[1]), np.array(MEANS[0])).item()
PANELS = [("a", 1.5), ("b", 1.3)]


def exact_grid(x, prefix=(T1,), upto=HORIZON):
    """Ends of the exact grid t_{l+1} = ceil(t_l^x) continuing prefix; the last end is > upto."""
    ends = list(prefix)
    while ends[-1] <= upto:
        ends.append(math.ceil(ends[-1] ** x))
    return ends


# ----------------------------------------------------------------------------- event simulation

def first_true(f, M):
    """f monotone (False then True) on 1..M: smallest j with f(j), or M if f(M) is False."""
    if M <= 0:
        return 0
    lo, step = 0, 1
    while True:
        hi = min(lo + step, M)
        if f(hi):
            break
        if hi == M:
            return M
        lo, step = hi, step * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if f(mid):
            hi = mid
        else:
            lo = mid
    return hi


def event_run(ends, horizon, cap, p_arm, sub, rrng):
    """One run of HY by events. ends: grid (the last end > horizon); rounds simulated up to cap
    (>= horizon); end_batch is called at the ends <= horizon only. Returns the segments
    (start round, length) of the pulls of arm sub, and the number of events."""
    hy = p0.HY(K, ATOMS, None, ends)
    N = np.zeros(K, dtype=np.int64)
    Nobs = np.zeros(K, dtype=np.int64)
    C = np.zeros((1, K, len(ATOMS)), dtype=np.int64)
    starts, lens = [], []
    state = {"t": 0, "events": 0}

    def pull(c, n):
        t = state["t"]
        if c == sub:
            if starts and starts[-1] + lens[-1] == t + 1:
                lens[-1] += n
            else:
                starts.append(t + 1)
                lens.append(n)
        N[c] += n
        state["t"] = t + n
        state["events"] += 1

    seen = []
    for e in ends:
        stop = min(e, cap)
        while state["t"] < stop:
            t = state["t"]
            M = stop - t
            if hy.ell == 0:
                pull((t + 1 - 1) % K, 1)
                continue
            lead = int(hy.leader[0])
            o = 1 - lead
            if t + 1 <= hy.s:                                   # IMED phase
                M = min(stop, hy.s) - t
                Kt, y = hy.Kt[0], hy.y

                def J(c, n):
                    n = np.array([n], dtype=np.int64)
                    return (np.where(np.isinf(Kt[c]), np.inf, n * Kt[c]) + y * np.log(n))[0]
                Jl, Jo = J(lead, N[lead]), J(o, N[o])
                if Jl <= Jo:
                    nl = N[lead]
                    pull(lead, first_true(lambda j: J(lead, nl + j) > Jo, M))
                else:
                    no = N[o]
                    pull(o, first_true(lambda j: J(o, no + j) >= Jl, M))
            else:                                               # paced phase
                Kh = hy.Kh[0, o]
                rej = bool(hy.rejected[0, o])
                coef = (1.0 + hy.omega) * hy.y
                U = hy.U_next

                def need(tt, n_o):
                    if Kh > 0:
                        with np.errstate(divide="ignore", invalid="ignore"):
                            plan = np.ceil(coef * math.log(tt) / Kh)
                    else:
                        plan = 0.0
                    if np.isinf(Kh):
                        plan = 0.0
                    target = K - 1 + (np.minimum(U, plan) if rej else U)
                    return n_o < target
                no = N[o]
                if need(t + 1, no):
                    pull(o, 1)
                else:
                    pull(lead, first_true(lambda j: need(t + 1 + j, no), M))
        if e <= horizon and state["t"] == e:
            new = N - Nobs
            for c in range(K):
                s = rrng.binomial(new[c], p_arm[c])
                C[0, c, 1] += s
                C[0, c, 0] += new[c] - s
            Nobs = N.copy()
            seen.append(e)
            hy.end_batch(len(seen), list(seen), N[None, :].copy(), C.copy())
        if e >= cap:
            break
    assert state["t"] == cap
    return np.array(starts, dtype=np.int64), np.array(lens, dtype=np.int64), state["events"]


def counts_at(starts, lens, tq):
    """Number of pulls in rounds 1..t, for each t of tq, from the segments."""
    tq = np.asarray(tq, dtype=np.int64)
    if len(starts) == 0:
        return np.zeros(tq.shape, dtype=np.int64)
    cum = np.concatenate([[0], np.cumsum(lens)])
    j = np.searchsorted(starts, tq, side="right") - 1
    jj = np.maximum(j, 0)
    val = cum[jj] + np.clip(tq - starts[jj] + 1, 0, lens[jj])
    return np.where(j >= 0, val, 0)


def run_setup(panel_idx, nruns):
    """Arm permutations (as in experiments.py) and per-run reward seeds."""
    rng = np.random.default_rng([SEED, panel_idx])
    means = PROBS @ ATOMS
    perm = np.argsort(rng.random((nruns, K)), axis=1)
    p_runs = means[perm]                                     # Bernoulli means of the labels
    sub = np.argmin(p_runs, axis=1)
    return p_runs, sub


def _worker(args):
    ends, horizon, cap, p_arm, sub, seed = args
    s, l, ev = event_run(ends, horizon, cap, p_arm, sub, np.random.default_rng(seed))
    return s, l, ev


# ----------------------------------------------------------------------------- validation

def per_round(ends, horizon, p_runs, subs, seeds):
    """P000's per-round HY (vectorised over runs), rewards drawn as in event_run.
    Returns a boolean array (horizon, R): sub-optimal arm pulled at round t."""
    Rr = len(subs)
    hy = p0.HY(K, ATOMS, None, ends)
    rrngs = [np.random.default_rng(s) for s in seeds]
    N = np.zeros((Rr, K), dtype=np.int64)
    Nobs = np.zeros_like(N)
    C = np.zeros((Rr, K, len(ATOMS)), dtype=np.int64)
    rows = np.arange(Rr)
    ends_set = set(e for e in ends if e <= horizon)
    seen = []
    out = np.zeros((horizon, Rr), dtype=bool)
    for t in range(1, horizon + 1):
        a = hy.act(t, N)
        N[rows, a] += 1
        out[t - 1] = a == subs
        if t in ends_set:
            new = N - Nobs
            for r in range(Rr):
                for c in range(K):
                    s = rrngs[r].binomial(new[r, c], p_runs[r, c])
                    C[r, c, 1] += s
                    C[r, c, 0] += new[r, c] - s
            Nobs = N.copy()
            seen.append(t)
            hy.end_batch(len(seen), list(seen), N.copy(), C.copy())
    return out


def validate(VAL_HORIZON=VAL_HORIZON):
    ends = exact_grid(1.5, upto=VAL_HORIZON)
    p_runs, subs = run_setup(99, VAL_RUNS)
    seeds = [[SEED, 99, r] for r in range(VAL_RUNS)]
    t0 = time.time()
    ref = per_round(ends, VAL_HORIZON, p_runs, subs, seeds)
    t1 = time.time()
    tq = np.arange(1, VAL_HORIZON + 1)
    ndiff, maxdiff, nseqdiff = 0, 0, 0
    for r in range(VAL_RUNS):
        s, l, _ = event_run(ends, VAL_HORIZON, VAL_HORIZON, p_runs[r], subs[r],
                            np.random.default_rng(seeds[r]))
        ev = counts_at(s, l, tq)
        pr = np.cumsum(ref[:, r])
        d = np.abs(ev - pr).max()
        if d > 0:
            ndiff += 1
            maxdiff = max(maxdiff, int(d))
    t2 = time.time()
    e = max(v for v in ends if v <= VAL_HORIZON)
    s_e = math.floor(e ** (1.0 + (1.0 / math.log(math.log(e)) if e >= math.e ** math.e else 1.0)))
    paced = ""
    if s_e < VAL_HORIZON:
        npaced = ref[s_e:].sum(axis=0)
        paced = (f"; paced phase of the batch after {e} starts at s = {s_e + 1}: pulls of a in "
                 f"(s, {VAL_HORIZON}] per run: {npaced.tolist()}")
    msg = (f"validation (grid x=1.5, horizon {VAL_HORIZON}, {VAL_RUNS} runs, same reward draws): "
           f"count paths N_a(t) compared at every round t <= {VAL_HORIZON}; runs that differ: "
           f"{ndiff}; max |difference| {maxdiff}; final N_a per-round mean "
           f"{ref.sum(axis=0).mean():.2f}; per-round {t1 - t0:.1f}s, events {t2 - t1:.1f}s"
           + paced)
    print(msg, flush=True)
    return msg


# ----------------------------------------------------------------------------- postponed learners

def windows(ends, x, horizon):
    """Per learner: list of (k, t_k, T_k, t_{k+1}) for the ends t_k <= horizon (k >= 1)."""
    out = {}
    inner = [e for e in ends if e <= horizon]
    for eta in ETAS:
        y = x * x / (x + eta)
        # thinned grid: t~_1 = t_1, t~_{k+1} = min{t_l >= t~_k^y}; equal to the grid since 1 < y < x
        thin = [ends[0]]
        while thin[-1] <= horizon:
            thr = thin[-1] ** y
            thin.append(min(e for e in ends if e >= thr))
        assert thin == ends[:len(thin)], ("thinned grid differs", y)
        out[f"Pi^(y), eta={eta}"] = (y, [(k + 1, tk, math.ceil(tk ** y), ends[k + 1])
                                         for k, tk in enumerate(inner)])
    out["Pi^(inf)"] = (math.inf, [(k + 1, tk, ends[k + 1], ends[k + 1]) for k, tk in enumerate(inner)])
    return out


def postponed_counts(segs, pts, wins):
    """Counts of a for one learner at the checkpoints pts, for all runs; and window statistics."""
    Rr = len(segs)
    out = np.zeros((Rr, len(pts)))
    stats = []
    for k, tk, Tk, tn in wins:
        stats.append({"k": k, "tk": tk, "Tk": Tk, "D": Tk - tk, "L": 1 + math.log(tk),
                      "rare": 0, "r": [0, 0, 0, 0]})
    for r, (s, l) in enumerate(segs):
        hy = counts_at(s, l, pts).astype(float)
        cur = hy.copy()
        for st in stats:
            tk, Tk, D, L = st["tk"], st["Tk"], st["D"], st["L"]
            base, endc = counts_at(s, l, [tk, Tk])
            ma = int(endc - base)
            mc = [ma, D - ma]                                   # arm a, other arm
            rr = None
            for cand in range(1, K + 2):
                if not any(D / L ** (2 * cand + 2) <= m < D / L ** (2 * cand) for m in mc):
                    rr = cand
                    break
            st["r"][rr] += 1
            F = [m >= D / L ** (2 * rr) for m in mc]
            msk = (pts > tk) & (pts <= Tk)
            i = pts[msk] - tk
            if F[0] and F[1]:
                continue                                       # same order as HY
            if F[0]:
                cur[msk] = base + np.minimum(i, ma)
            else:
                st["rare"] += 1
                cur[msk] = base + np.maximum(0, i - (D - ma))
        out[r] = cur
    return out, stats


# ----------------------------------------------------------------------------- main

def checkpoints(all_wins, all_ends):
    pts = set(int(v) for v in np.round(np.logspace(1, math.log10(HORIZON), 400)))
    for ends in all_ends:
        for e in ends:
            if e <= HORIZON:
                pts.update([e, e + 1])
    for wins in all_wins:
        for _, (y, wl) in wins.items():
            for k, tk, Tk, tn in wl:
                D = Tk - tk
                L = 1 + math.log(tk)
                pts.update([Tk, Tk + 1, tk + max(1, math.floor(D / L ** (2 * K + 4)))])
                qs = np.unique(np.round(np.logspace(0, math.log10(max(D, 1)), 60)).astype(int))
                pts.update(int(Tk - q) for q in qs)
    return np.array(sorted(p for p in pts if 10 <= p <= HORIZON), dtype=np.int64)


def simulate_panel(idx, ends, pool):
    cap = min(e for e in ends if e > HORIZON)
    p_runs, sub = run_setup(idx, R)
    jobs = [(ends, HORIZON, cap, p_runs[r], int(sub[r]), [SEED, idx, r]) for r in range(R)]
    res = pool.map(_worker, jobs, chunksize=4)
    segs = [(s, l) for s, l, _ in res]
    events = [ev for _, _, ev in res]
    return segs, events, cap


def stats_line(v):
    m = v.mean(axis=0)
    se = v.std(axis=0, ddof=1) / math.sqrt(v.shape[0])
    return m, m - 1.96 * se, m + 1.96 * se


def main():
    t_start = time.time()
    os.makedirs(RESULTS, exist_ok=True)
    log = []
    log.append(f"experiments_postponed.py: R = {R}, horizon {HORIZON}, seed {SEED}, means {MEANS} "
               f"(arm labels permuted uniformly per run), K_inf = kl(0.5, 0.8) = {KINF:.6f}")
    if not SKIP_VALIDATION:                                     # --test: quick tests only
        log.append(validate())
        log.append(validate(VAL_HORIZON_PACED))
    grids = {name: exact_grid(x) for name, x in PANELS}
    wins = {name: windows(grids[name], x, HORIZON) for name, x in PANELS}
    sims = {}
    with mp.Pool(min(4, os.cpu_count() or 1)) as pool:
        for idx, (name, x) in enumerate(PANELS):
            t0 = time.time()
            sims[name] = simulate_panel(idx, grids[name], pool) + (time.time() - t0,)
        # (c) a grid built against HY by the stage rule of Lemma B.5 (delta = 0.1), from (a)
        x, delta, e0 = 1.5, 0.1, 1170
        ga = grids["a"]
        e1 = ga[ga.index(e0) + 1]
        lo_u = math.ceil(e0 ** ((1 - delta) * x * x / (x + delta)))
        while math.log(lo_u - 1) / math.log(e0) >= (1 - delta) * x * x / (x + delta):
            lo_u -= 1
        while math.log(lo_u) / math.log(e0) < (1 - delta) * x * x / (x + delta):
            lo_u += 1
        us = np.arange(lo_u, e1 + 1)
        f = np.mean([counts_at(s, l, us) for s, l in sims["a"][0]], axis=0)
        u = int(us[np.argmin(f / np.log(us))])
        cgrid = exact_grid(x, prefix=tuple(ga[:ga.index(e0) + 1]) + (u,))
        cinfo = (f"(c) stage rule: in ({e0}, {e1}], rounds u with log u/log {e0} >= "
                 f"(1-delta) x^2/(x+delta) = {(1 - delta) * x * x / (x + delta):.6f} (delta = "
                 f"{delta}) are u >= {lo_u}; argmin of f(u)/log u (f = mean count of a of HY on grid "
                 f"(a), the {R} runs of panel (a)) is u = {u}, f(u)/log u = "
                 f"{f[us == u][0] / math.log(u):.3f} (at {lo_u}: {f[0] / math.log(lo_u):.3f}, "
                 f"at {e1}: {f[-1] / math.log(e1):.3f})")
        PANELS.append(("c", x))
        grids["c"] = cgrid
        wins["c"] = {}
        t0 = time.time()
        sims["c"] = simulate_panel(2, cgrid, pool) + (time.time() - t0,)
    pts = checkpoints(list(wins.values()), list(grids.values()))
    log.append(f"{len(pts)} checkpoints in [10, {HORIZON}]")
    curves = {}
    if True:
        for idx, (name, x) in enumerate(PANELS):
            segs, events, cap, dt = sims[name]
            ends = grids[name]
            log.append("")
            if name == "c":
                log.append(f"=== panel (c): grid 8, 23, 111, 1170, u, then t_(l+1) = ceil(t_l^{x}); "
                           f"HY only; x/K = {x / KINF:.3f}, x^2/K = {x * x / KINF:.3f}")
                log.append(cinfo)
            else:
                log.append(f"=== panel ({name}): exact grid t_1 = 8, t_(l+1) = ceil(t_l^{x}); x/K = "
                           f"{x / KINF:.3f}, x^2/K = {x * x / KINF:.3f}")
            log.append(f"ends <= horizon: {[e for e in ends if e <= HORIZON]}; next end {cap} "
                       f"(HY's actions simulated without rewards up to it)")
            log.append(f"simulation {dt:.1f}s; events per run: mean "
                       f"{np.mean(events):.0f}, max {max(events)}")
            hyc = np.array([counts_at(s, l, pts) for s, l in segs], dtype=float)
            learners = {"HY": (None, hyc, None)}
            for lname, (y, wl) in wins[name].items():
                cnt, st = postponed_counts(segs, pts, wl)
                learners[lname] = (y, cnt, st)
            for lname, (y, cnt, st) in learners.items():
                if st is None:
                    continue
                log.append(f"-- {lname}" + (f", y = {y:.6f}" if math.isfinite(y) else ""))
                log.append("   k   t~_k        T_k           D_k           L_k     D/L^2        "
                           "D/L^4        frac a rare  r=1/2/3        t*_k - t~_k")
                for d in st:
                    ts = math.floor(d["D"] / d["L"] ** (2 * K + 4))
                    log.append(f"  {d['k']:2d}  {d['tk']:<10d}  {d['Tk']:<12d}  {d['D']:<12d}  "
                               f"{d['L']:6.3f}  {d['D'] / d['L'] ** 2:11.4g}  "
                               f"{d['D'] / d['L'] ** 4:11.4g}  {d['rare'] / R:6.3f}       "
                               f"{d['r'][1]}/{d['r'][2]}/{d['r'][3]}   {ts}" +
                               ("" if ts >= 1 else "  (t*_k < t~_k + 1)"))
            log.append("-- E N_a(t)/log t at the batch ends e <= horizon (at e, and min over "
                       "checkpoints of (e_prev, e]), per learner")
            bounds = [e for e in ends if e <= HORIZON] + [HORIZON]
            for lname, (y, cnt, st) in learners.items():
                m, lo, hi = stats_line(cnt)
                ratio = m / np.log(pts)
                curves[(name, lname)] = (m, lo, hi)
                log.append(f"   {lname}:")
                prev = 0
                for b in bounds:
                    msk = (pts > prev) & (pts <= b)
                    if msk.any():
                        j = np.argmin(np.where(msk, ratio, np.inf))
                        at = ratio[pts == b][0] if (pts == b).any() else float("nan")
                        log.append(f"     ({prev}, {b}]: at {b}: {at:.3f}; min {ratio[j]:.3f} "
                                   f"at t = {pts[j]}" + ("  [horizon]" if b == HORIZON else ""))
                    prev = b
            print(f"panel {name} done, {time.time() - t_start:.0f}s", flush=True)
    with open(os.path.join(RESULTS, "postponed.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        head = ["t"]
        keys = [k for k in curves]
        for name, lname in keys:
            head += [f"({name}) {lname}|{s}" for s in ("mean", "lo", "hi")]
        w.writerow(head)
        for j, t in enumerate(pts):
            row = [int(t)]
            for key in keys:
                row += [f"{v[j]:.3f}" for v in curves[key]]
            w.writerow(row)
    log.append("")
    log.append(f"wall time {time.time() - t_start:.0f}s")
    with open(os.path.join(RESULTS, "postponed_log.txt"), "w") as fh:
        fh.write("\n".join(log) + "\n")
    figure(pts, curves, grids, wins)
    print("\n".join(log))


def figure(pts, curves, grids, wins):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fig, axes = plt.subplots(len(PANELS), 1, figsize=(7.0, 6.5 if len(PANELS) == 2 else 9.5))
    styles = ["-", "--", "-.", ":"]
    for ax, (name, x) in zip(axes, PANELS):
        lnames = ["HY"] + list(wins[name].keys())
        for k, lname in enumerate(lnames):
            m, lo, hi = curves[(name, lname)]
            if lname == "HY":
                lab = "HY"
            elif lname == "Pi^(inf)":
                lab = r"$\Pi^{(\infty)}$"
            else:
                y = wins[name][lname][0]
                lab = r"$\Pi^{(y)}$, $\eta=%s$ ($y=%.3f$)" % (lname.split("=")[1], y)
            ax.plot(pts, m / np.log(pts), styles[k], color="C%d" % k, lw=1.1, label=lab)
            ax.fill_between(pts, lo / np.log(pts), hi / np.log(pts), color="C%d" % k, alpha=0.2)
        ax.axhline(x / KINF, color="k", lw=0.8)
        ax.axhline(x * x / KINF, color="k", lw=0.8, ls=(0, (6, 2, 1, 2)))
        ax.text(12, x / KINF * 1.03, r"$x/\mathcal{K}_{\inf}$", fontsize=9)
        ax.text(12, x * x / KINF * 1.03, r"$x^2/\mathcal{K}_{\inf}$", fontsize=9)
        for e in grids[name]:
            if e <= HORIZON:
                ax.axvline(e, color="grey", lw=0.6, ls=":")
        ax.set_xscale("log")
        ax.set_xlim(10, HORIZON)
        ax.set_ylim(0, 1.6 * x * x / KINF)
        ax.set_ylabel(r"$\mathbb{E}[N_a(t)]/\log t$")
        if name == "c":
            u = grids["c"][4]
            ax.set_title(r"(c) ends $8, 23, 111, 1170, u=%d$, then $t_{\ell+1}=\lceil t_\ell^{%s}"
                         r"\rceil$ (stage rule against HY)" % (u, x), fontsize=9)
        else:
            ax.set_title(r"(%s) $t_1=8$, $t_{\ell+1}=\lceil t_\ell^{%s}\rceil$" % (name, x),
                         fontsize=9)
        ax.legend(fontsize=7, loc="upper right")
    axes[-1].set_xlabel("round $t$ (dotted verticals: batch ends)")
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "fig2_postponed.pdf"))


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--validate":
        validate(int(sys.argv[2]) if len(sys.argv) > 2 else VAL_HORIZON)
    else:
        main()
