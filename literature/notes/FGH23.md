# FGH23: constrained decision-estimation coefficient

| | |
|---|---|
| Work | D. J. Foster, N. Golowich, Y. Han, *Tight Guarantees for Interactive Decision Making with the Decision-Estimation Coefficient*, arXiv preprint, 2023 |
| Identifiers | arXiv 2301.08215 (v1) |
| Read | arXiv PDF, text layer: statements of Theorems 2.2 and 3.2 and the remarks after them. Not read: the definitions in full, the proofs |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Theorem 2.2 (lower bound, regret).** For a class of models and every algorithm, some model has a regret at least of order $T$ times the constrained coefficient at the radius $\varepsilon(T)\approx1/\sqrt T$, up to logarithms, under a condition on this coefficient.
- **Theorem 3.2 (upper bound, regret).** An algorithm attains $T$ times this coefficient at a radius $\approx\sqrt{\mathrm{Est}/T}$, up to logarithms, under assumptions on the class.

So the coefficient describes the *minimax* regret of a class. The statements do not concern the trade-off between the regret on a trusted part of the class and elsewhere.

## Where Incognita uses it

- P021: related work of `thm:testing` and `oq:least-product`. No proof uses it.
