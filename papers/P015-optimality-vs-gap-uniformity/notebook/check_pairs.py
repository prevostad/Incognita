"""P015: when does the second pair (net and plan of degree 1/2) of NAP bind? Compares the targets with and without it
along simulated paths, and records the fraction of (run, block) pairs where it raises the target of the bad arm.

    python3 notebook/check_pairs.py        (a few seconds)
"""
import numpy as np

import algos

OM = 0.1


def first_pair_only(st, x, s, beta, omega):
    """The targets without the second pair."""
    r = np.arange(st.runs)
    lead = np.argmax(st.mean, axis=1)
    W, N, M, ls = st.disp.sum(axis=1), st.N, st.mean, np.log(s)
    Nb, Mb = N[r, lead][:, None], M[r, lead][:, None]
    H = N * Nb / (N + Nb)
    sep = 0.5 * H * (Mb - M) ** 2                     # two arms: the evidence is W + sep for the non-leader
    net = np.exp(np.maximum((1 + omega / 4) * x * ls - W[:, None] - sep, 0) / beta)
    bud = np.maximum((1 + omega) * x ** 2 * ls - (1 + beta) * W, 0)[:, None]
    den = (1 + beta) * sep - bud
    form = np.where(bud == 0, 0.0, np.where(den > 0, beta * H * bud / np.where(den > 0, den, 1), np.inf))
    return np.minimum(np.maximum(net, np.minimum(form, N * max(ls, 1.0) ** 2)), s / (4 * st.K))


def main():
    x = 1.4
    full = algos.nap_targets
    for horizon, beta, gap in [(3e5, 1.6, 0.2), (3e5, 2.8, 0.2), (1e30, 2.8, 1.0), (1e30, 2.8, 1e-3), (1e30, 10.0, 0.1),
                               (1e30, 10.0, 1e-3)]:
        tot = np.zeros(2)

        def spy(st, xl, s, b, om):
            lead, T = full(st, xl, s, b, om)
            T1 = first_pair_only(st, xl, s, b, om)
            other = 1 - lead
            r = np.arange(st.runs)
            assert np.all(T[r, other] >= T1[r, other] * (1 - 1e-9))
            tot[:] += [np.sum(T[r, other] > np.maximum(T1[r, other], st.N[r, other]) * (1 + 1e-9)), st.runs]
            return lead, T

        algos.nap_targets = spy
        algos.nap([0.5 + gap / 2, 0.5 - gap / 2], algos.power_grid(10, x, horizon), 4000,
                  np.random.default_rng(1), beta, OM)
        print(f"horizon {horizon:.0e}, beta {beta}, gap {gap}: the second pair binds in {tot[0] / tot[1]:.2%} of the blocks")
    algos.nap_targets = full


if __name__ == "__main__":
    main()
