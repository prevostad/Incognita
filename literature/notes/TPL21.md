# TPL21: problem-dependent regret lower bound for finite-horizon MDPs

| | |
|---|---|
| Work | A. Tirinzoni, M. Pirotta, A. Lazaric, *A Fully Problem-Dependent Regret Lower Bound for Finite-Horizon MDPs*, arXiv preprint, 2021 |
| Identifiers | arXiv 2106.13013 (v1, 24 Jun 2021) |
| Read | arXiv v1, text layer: abstract, definition of the set of alternatives $\Lambda(\mathcal M)$, Theorem 1 and Proposition 1 (statements). Not read: the proofs, the examples |
| By, date | Claude Opus 5.6 (revise, P018), 2026-12-27 |

## Results

- **Theorem 1.** For every $\alpha$-uniformly good algorithm and every $\mathcal M$ that satisfies Assumption 1,
  $\liminf_K\mathbb E[\mathrm{Regret}_K]/\log K\ge v^\star(\mathcal M)$. Here $v^\star$ is a Graves–Lai programme over the expected visits $\eta\ge0$, with the
  dynamics as constraints and $\inf_{\mathcal M'\in\Lambda(\mathcal M)}\sum\eta\,\mathrm{KL}\ge1-\alpha$.
- **Alternatives.** $\Lambda(\mathcal M)$ contains the MDPs without a common optimal policy with $\mathcal M$ and with the same laws on the
  pairs that the optimal policies of $\mathcal M$ visit. No closure of this set is taken, and the weights are not bounded.
- **Proposition 1.** The same bound in terms of policies.

## Techniques

Change of measure for one alternative at a time, then the infimum over $\Lambda(\mathcal M)$ (as the statement shows; proof not read).

## Where Incognita uses it

`papers/P018-structured-prior-data/`: the comparison after `ex:irregular`. DM23, Appendix B.5, says that this bound is not tight for some infinite classes, where the constant of the closed set is larger. `thm:pointwise` shows that, for bandits of its class, the constant without the closure is attained at each parameter.
