"""The runs of Rounded-Transfer^+ in fig:counts of P013: mode rfast of sim_refined13.py, T = 3000,
seeds 100 to 123, c = 25 (out_rfast_a.txt, out_rfast_b.txt) and c = 5 (out5_rfast_a.txt,
out5_rfast_b.txt); then python3 fig13.py. Prints the number of tests left undecided.
Usage, from this directory: python3 rfast13.py (4 processes).
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from multiprocessing import Pool
from sim_refined13 import FastTVIndex, run_sim


def job(a):
    c, seed = a
    FastTVIndex.stats.update(dual=0, pair=0, undecided=0)
    return c, seed, run_sim("rfast", c, 3000, seed), FastTVIndex.stats["undecided"]


if __name__ == "__main__":
    with Pool(4) as pool:
        res = pool.map(job, [(c, s) for c in (25.0, 5.0) for s in range(100, 124)], chunksize=1)
    print("undecided tests:", sum(r[3] for r in res))
    for pre, c in (("out_rfast_", 25.0), ("out5_rfast_", 5.0)):
        for half, lo in (("a", 100), ("b", 112)):
            with open(pre + half + ".txt", "w") as f:
                for r in res:
                    if r[0] == c and lo <= r[1] < lo + 12:
                        print("rfast", c, r[1], *r[2], file=f)
