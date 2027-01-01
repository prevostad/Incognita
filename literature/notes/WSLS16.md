# WSLS16: conservative bandits

| | |
|---|---|
| Work | Y. Wu, R. Shariff, T. Lattimore, C. Szepesvári, *Conservative Bandits*, ICML 2016, PMLR 48:1254-1262 |
| Identifiers | arXiv 1602.04282 (v1) |
| Read | arXiv PDF, text layer: §3.1 to §3.3 (the constraint (5), the budget (6), Algorithm 1, Theorem 2, statement). Not read: the proofs, the other sections |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Constraint (5).** At every round $t$, the sum of the means of the pulled arms is at least $(1-\alpha)\mu_0t$, where $\mu_0$ is the mean of a default arm.
- **Budget (6).** The difference of the two sides. Algorithm 1 (Conservative UCB) pulls the arm of UCB if a lower confidence bound of the budget stays nonnegative, and the default arm otherwise.
- **Theorem 2.** With probability at least $1-\delta$ the constraint holds at every round, and the regret is that of UCB plus a term of order $K\log/(\alpha\mu_0)$ divided by gaps.

## Techniques

A budget, built from confidence bounds, limits what the exploration may lose against a default arm.

## Where Incognita uses it

- P021: earliest source found for the budget of `def:challenge`. There the roles are exchanged: the budget limits the trust in the base learner.
