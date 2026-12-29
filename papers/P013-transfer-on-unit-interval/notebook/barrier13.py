"""The runs of the section "Numerical experiments" of P013 on a grid that is too fine
(prop:grid-barrier): refined grid M_t = ceil(80 log(t v 3)), no bonus, c = 25, T = 3000, seeds 100 to
107, on ex:instance. For each seed: the pulls of arm 2, the number of rounds t > 2 at which both
indices are empty (-infinity), only that of arm 1, only that of arm 2, none, and the number of tests
of sim_refined13.py that its two bounds left undecided. "Empty" rests on a dual value above the rate,
"not empty" on an explicit feasible pair of cost at most the rate (erratum E4).
Usage, from this directory: python3 barrier13.py (4 processes; writes barrier13.txt).
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from multiprocessing import Pool
from sim_refined13 import FastTVIndex, run_sim

T, C, SEEDS = 3000, 25.0, range(100, 108)


def job(seed):
    rec = []
    FastTVIndex.stats.update(dual=0, pair=0, undecided=0)
    pulls = run_sim("barrier", C, T, seed, rec)[-1]
    n = [sum(1 for r in rec if r == p) for p in [(True, True), (True, False), (False, True), (False, False)]]
    assert sum(n) == T - 2
    return seed, pulls, n, FastTVIndex.stats["undecided"]


if __name__ == "__main__":
    lines = ["seed | pulls of arm 2 | rounds with both indices empty, only arm 1, only arm 2, none | undecided tests"]
    res = []
    with Pool(4) as pool:
        for seed, pulls, n, und in pool.imap(job, SEEDS, chunksize=1):
            res.append((pulls, n[0], n[0] + n[1]))
            lines.append(f"{seed} | {pulls:4d} | " + " ".join(f"{v:4d}" for v in n) + f" | {und}")
            print(lines[-1], flush=True)
    for name, col in zip(["pulls of arm 2", "both indices empty", "index of arm 1 empty"], zip(*res)):
        lines.append(f"{name}: mean {sum(col) / len(col):.1f}, min {min(col)}, max {max(col)}")
        print(lines[-1])
    open("barrier13.txt", "w").write("\n".join(lines) + "\n")
