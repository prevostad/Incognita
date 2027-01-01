# SZZ23b: optimality, consistency and tail risk

| | |
|---|---|
| Work | D. Simchi-Levi, Z. Zheng, F. Zhu, *Stochastic Multi-armed Bandits: Optimal Trade-off among Optimality, Consistency, and Tail Risk*, NeurIPS 2023 |
| Identifiers | — |
| Read | NeurIPS proceedings PDF, text layer: §2.2, §3.1 (Theorem 3.1, Corollary 3.2, Table 1). Not read: the proofs, §3.2 in detail, §4 |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Definitions.** A policy is $\alpha$-optimal if its worst expected regret is $T^{\alpha+o(1)}$, and $\beta$-consistent if its expected regret is $T^{\beta+o(1)}$ on each instance.
- **Theorem 3.1.** If a policy is $\beta$-consistent, the probability of a regret of order $T^\delta$, $\delta>\beta$, cannot decrease like $\exp(-T^\gamma)$ with $\gamma>\beta$; a similar statement holds for $\alpha$-optimal policies and the worst case.
- Policies of elimination type attain these orders (Theorem 3.3, not read in detail).

The same requirement $T^{\beta+o(1)}$ on all the instances is made; the price is in the tail of the regret, in powers of $T$, and not in the constant of $\log T$.

## Where Incognita uses it

- P021: related work of `def:profile` and `thm:main`.
