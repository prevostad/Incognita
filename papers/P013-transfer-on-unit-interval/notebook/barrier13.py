"""The run of the section "Numerical experiments" of P013 on the grid-size barrier (prop:grid-barrier):
refined grid M_t = ceil(80 log(t v 3)), no bonus, c = 25, T = 3000, seeds 100 to 107, on ex:instance.
For each seed: the pulls of arm 2, and the number of rounds t > 2 at which both indices are empty
(-infinity), only that of arm 1, only that of arm 2, none. An index is declared empty when the dual
value of thm:tv-dual at mu = 0, a lower bound of the cost of every pair, exceeds the rate.
Usage, from this directory: python3 barrier13.py (4 processes, about 5 minutes; writes barrier13.txt).
"""
from multiprocessing import Pool
from sim_refined13 import run_sim

T, C, SEEDS = 3000, 25.0, range(100, 108)


def job(seed):
    rec = []
    pulls = run_sim("barrier", C, T, seed, rec)[-1]
    n = [sum(1 for r in rec if r == p) for p in [(True, True), (True, False), (False, True), (False, False)]]
    assert sum(n) == T - 2
    return seed, pulls, n


if __name__ == "__main__":
    lines = ["seed | pulls of arm 2 | rounds with both indices empty, only arm 1, only arm 2, none"]
    with Pool(4) as pool:
        for seed, pulls, n in pool.imap(job, SEEDS, chunksize=1):
            lines.append(f"{seed} | {pulls:4d} | " + " ".join(f"{v:4d}" for v in n))
            print(lines[-1], flush=True)
    open("barrier13.txt", "w").write("\n".join(lines) + "\n")
