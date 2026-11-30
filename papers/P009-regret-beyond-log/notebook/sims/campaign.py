"""The campaign of section sec:examples: job list, seeds, run counts. Each job writes ../out/<name>.npz.

Usage (4 workers, about 15 minutes on 4 cores):  python3 campaign.py --worker i --nworkers 4   (i = 0..3)
         list the jobs:                          python3 campaign.py --list
Jobs are spread over the workers by decreasing estimated cost (deterministic).
"""
import argparse, json, math, os, sys, time
import numpy as np
import banditlib as bl
import twostacks as ts

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "out")
T2 = (1000, 3162, 10000, 31623, 100000)            # K = 2: five horizons (half decades)
T10 = (1000, 10000, 100000)                         # K = 10
NS_LANE = {2: 70e-9, 10: 150e-9}                    # cost of one lane-round (server, numpy), for the schedule


def mc_gaps(T, K, per_decade):
    lo = 0.4 * math.sqrt(K / T)
    m = int(math.ceil(per_decade * math.log10(1.0 / lo)))
    g = np.logspace(math.log10(lo), 0.0, m + 1)
    return np.unique(np.concatenate([g, [1.0 / math.log(T), 3.0 / math.log(T)]]))


def jobs():
    J = []
    # (1) exact representation, K = 2, the three frozen indices
    R_ts = {1000: 480000, 3162: 320000, 10000: 200000, 31623: 120000, 100000: 80000}
    for i, T in enumerate(T2):
        J.append(dict(name=f"ts_K2_T{T}", kind="twostack", T=T, K=2, R=R_ts[T], seed=1000 + i,
                      cost=R_ts[T] * T * 52e-9))
    # (2) K = 2, gap profile by simulation: the anytime algorithms everywhere, the frozen ones as a check
    R2 = {1000: 16000, 3162: 8000, 10000: 4000, 31623: 2000, 100000: 1200}
    for i, T in enumerate(T2):
        g = mc_gaps(T, 2, 6)
        for alg in bl.ALGS:
            if alg in bl.FROZEN and T not in (1000, 10000, 100000):
                continue
            if alg in ("KL-UCB-switch", "MOSS") and T == 100000:
                continue
            J.append(dict(name=f"mc_K2_T{T}_{alg}", kind="mc", T=T, K=2, alg=alg, gaps=g.tolist(), R=R2[T],
                          seed=2000 + i, cost=len(g) * R2[T] * T * NS_LANE[2]))
    # (3) K = 10: one optimal arm and nine arms at the gap Delta
    R10 = {1000: 4800, 10000: 1200, 100000: 300}
    for i, T in enumerate(T10):
        g = mc_gaps(T, 10, 4)
        for alg in bl.ALGS:
            J.append(dict(name=f"mc_K10_T{T}_{alg}", kind="mc", T=T, K=10, alg=alg, gaps=g.tolist(), R=R10[T],
                          seed=3000 + i, cost=len(g) * R10[T] * T * NS_LANE[10] + T * 1e-4))
    # (4) regret against t on three instances, horizon 1e5
    T = 100000
    Lg = math.log(T)
    inst = {
        "hard2": [0.26, 0.0],                                                     # gap 3 / log T (sec:examples)
        "geo10": [0.0] + [-(1.0 / Lg) * Lg ** (k / 8.0) for k in range(9)],      # gaps 1/log T ... 1
        "minimax10": [0.0] + [-2.0 * math.sqrt(10 / T)] * 9,                     # gaps 2 sqrt(K/T)
    }
    Rf = {"hard2": 4000, "geo10": 600, "minimax10": 600}
    for j, (nm, mus) in enumerate(inst.items()):
        K = len(mus)
        for alg in bl.ALGS:
            J.append(dict(name=f"curve_{nm}_{alg}", kind="curve", T=T, K=K, alg=alg, mus=mus, R=Rf[nm],
                          seed=4000 + j, cost=Rf[nm] * T * NS_LANE[2 if K == 2 else 10] + T * 1e-4))
    return J


def schedule(J, nw):
    load = [0.0] * nw
    assign = [[] for _ in range(nw)]
    for j in sorted(J, key=lambda j: -j["cost"]):
        w = int(np.argmin(load))
        load[w] += j["cost"]
        assign[w].append(j)
    return assign, load


def run_mc(j):
    T, K, R = j["T"], j["K"], j["R"]
    gaps = np.array(j["gaps"])
    G = len(gaps)
    mus = np.zeros((G * R, K))
    mus[:, 1:] = -np.repeat(gaps, R)[:, None]
    runs = np.tile(np.arange(R), G)
    o = bl.simulate(j["alg"], mus, T, runs, j["seed"], use_is=True, ts_seed=j["seed"] * 7919 + bl.ALGS.index(j["alg"]))
    Na = o["N"][:, 1:].mean(axis=1).reshape(G, R)          # mean count of the sub-optimal arms
    w = o["w"].reshape(G, R)
    EN, EN_se = bl.wmean_se(Na, w, axis=1)
    reg = (K - 1) * gaps[:, None] * Na
    R_mean, R_se = bl.wmean_se(reg, w, axis=1)
    return dict(gaps=gaps, EN=EN, EN_se=EN_se, regret=R_mean, regret_se=R_se, R=R, T=T, K=K,
                raw_w=w.astype(np.float32), raw_Na=Na.astype(np.float32))


def run_curve(j):
    T, K, R = j["T"], j["K"], j["R"]
    mus = np.tile(np.array(j["mus"]), (R, 1))
    ck = np.unique(np.round(np.logspace(math.log10(K), math.log10(T), 80)).astype(int))
    o = bl.simulate(j["alg"], mus, T, np.arange(R), j["seed"], use_is=True, checkpoints=ck,
                    ts_seed=j["seed"] * 7919 + bl.ALGS.index(j["alg"]))
    m, se = bl.wmean_se(o["reg"], o["w"], axis=0)
    return dict(t=o["t"], regret=m, regret_se=se, R=R, T=T, K=K, mus=np.array(j["mus"]),
                raw_w=o["w"].astype(np.float32), raw_reg=o["reg"].astype(np.float32))


def run_twostack(j, log):
    o = ts.two_stack_campaign(j["T"], j["K"], list(bl.FROZEN), j["R"], j["seed"], batches=6, chunk=3000, log=log)
    res = dict(gaps=o["deltas"], xs=o["xs"], R=o["R"], T=j["T"], K=j["K"])
    for a in bl.FROZEN:
        for k, v in o[a].items():
            res[f"{a}|{k}"] = v
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--worker", type=int, default=0)
    ap.add_argument("--nworkers", type=int, default=4)
    ap.add_argument("--list", action="store_true")
    a = ap.parse_args()
    # only the jobs whose output is missing are scheduled (second campaign of 2026-11-30: ADA-UCB added)
    J = [j for j in jobs() if not os.path.exists(os.path.join(OUT, j["name"] + ".npz"))]
    for j in J:
        if j.get("alg") == "ADA-UCB" and j["K"] == 10:   # its index costs O(K^2) per lane and round
            j["cost"] *= 3
    assign, load = schedule(J, a.nworkers)
    if a.list:
        for w in range(a.nworkers):
            print(f"worker {w}: {load[w]:.0f} s estimated, {len(assign[w])} jobs")
        print(f"total {sum(load):.0f} s")
        return
    os.makedirs(OUT, exist_ok=True)
    for j in assign[a.worker]:
        path = os.path.join(OUT, j["name"] + ".npz")
        if os.path.exists(path):
            continue
        t0 = time.time()
        log = lambda s: print(s, flush=True)
        log(f"[w{a.worker}] start {j['name']} (estimated {j['cost']:.0f} s)")
        if j["kind"] == "mc":
            res = run_mc(j)
        elif j["kind"] == "curve":
            res = run_curve(j)
        else:
            res = run_twostack(j, log)
        res["seconds"] = time.time() - t0
        res["seed"] = j["seed"]
        np.savez(path + ".tmp.npz", **res)
        os.replace(path + ".tmp.npz", path)
        log(f"[w{a.worker}] done {j['name']} in {res['seconds']:.0f} s")


if __name__ == "__main__":
    main()
