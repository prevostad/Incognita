"""Effect of the number of arms on the finite STC, for the hardest heights of family 2 (about a minute).
    python3 more_arms.py K M REPS CONF     # CONF: confirmation time of a found arm, times slope^2
"""
import sys
import numpy as np
import experiments as E

E.K, M, reps, conf = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
E.T = E.K * E.n
rng = np.random.default_rng(E.K)
g = np.zeros((reps, E.K))
g[:, :6], g[:, 6] = M, M + 2.3
v = E.stc_policy(g, rng, conf=conf)
print("K", E.K, "M", M, "conf", conf, "STC %.3f +- %.3f" % (v.mean(), 1.96 * v.std() / reps**0.5))
