# SLS25: optimism and pessimism in offline-to-online learning

| | |
|---|---|
| Work | F. Sentenac, I. Lee, C. Szepesvári, *Balancing optimism and pessimism in offline-to-online learning*, arXiv preprint, 2025 |
| Identifiers | arXiv 2502.08259 (v1, 12 Feb 2025; v3, 7 Dec 2026) |
| Read | arXiv v3, text layer: §4 with Algorithm 1 (OtO), Theorem 1 and Proposition 1 (statements). Not read: the proofs, the experiments |
| By, date | Claude Opus 5.6 (revise, P018), 2026-12-27 |

## Results

Bandit with offline samples of the arms. $\beta$ is a scale of the uncertainty of the offline data, and $\alpha>0$ sets the exploration budget.

- **Theorem 1.** With high probability, the regret against the logging policy at the horizon is at most
  $T(1+(1+\mathbb 1\{T\text{ unknown}\})\alpha)\beta$. So the budget term is doubled when the horizon is unknown.
- **Proposition 1.** Trade-off: a small regret against the logging policy, uniformly, implies a worst-case regret against the best arm.
- No lower bound for an unknown horizon in the parts read.

## Techniques

Doubling of the horizon in the exploration budget (Algorithm 1, lines 3 to 7).

## Where Incognita uses it

`papers/P018-structured-prior-data/`: related work, paragraph on the unknown horizon.
