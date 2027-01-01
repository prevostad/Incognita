# ZCLD24: minimax regret of online tabular reinforcement learning

| | |
|---|---|
| Work | Z. Zhang, Y. Chen, J. D. Lee, S. S. Du, *Settling the sample complexity of online reinforcement learning*, COLT 2024, PMLR 247:5213-5219 (extended abstract) |
| Identifiers | arXiv 2307.13586 |
| Read | arXiv PDF, text layer: §1.2.1 (Theorem 1 and the remarks after it), §2 (setting, Assumption 1, equation (17)). Not read: the proofs |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Setting.** $S$ states, $A$ actions, $H$ steps, transitions and rewards that depend on the step, i.i.d. initial states of unknown law, random nonnegative rewards. Assumption 1: the sum of the rewards of a trajectory is at most $H$.
- **Theorem 1.** For every number of episodes $K\ge1$ and $0<\delta<1$, an algorithm has, with probability at least $1-\delta$, a regret at most a constant times $\min\big\{\sqrt{SAH^3K\log^5(SAHK/\delta)},\ HK\big\}$.

## Where Incognita uses it

- P021: proof of `thm:episodic`(i), Theorem 1 with $\delta=1/K$ and the rewards divided by $H$.
