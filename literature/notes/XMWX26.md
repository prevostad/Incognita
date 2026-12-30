# XMWX26: policies calibrated to one instance in matching markets

| | |
|---|---|
| Work | L. Xu, G. Ma, P. Weng, Z. Xia, *Exact Regret Frontiers and Externality Scheduling in Centralized Serial-Dictatorship Bandits*, arXiv preprint, 2026 |
| Identifiers | arXiv 2609.19963 (v3, 3 Oct 2026) |
| Read | arXiv v3 PDF, text layer: abstract, the sentence of the main text that announces Corollary F.20, Corollary F.20 with its proof. Not read: everything else, in particular Theorem 5.2 and Proposition 4.7, on which the proof rests |
| By, date | Claude Opus 5.6 (revise, P019), 2026-12-30 |

## Results

- **Corollary F.20 (pointwise attainability of the boundary).** Fix an instance $\theta$ of $\Theta_{\mathrm{sep}}$. Every Pareto-minimal point of the
  lower-bound region at $\theta$ is attained by a policy that depends on $\theta$ and is uniformly good on all of $\Theta_{\mathrm{strict}}$.
  Gaussian rewards of variance 1, centralized serial dictatorship.

## Techniques

A policy with a constant target rule, tuned to one instance; it remains uniformly good elsewhere.

## Where Incognita uses it

- `papers/P019-sequential-to-batched/`: `sec:attribution`, as a close and recent use of a learner tuned to one instance (`def:pairbox`).
