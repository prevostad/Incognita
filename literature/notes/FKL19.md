# FKL19: model selection for contextual bandits with a test of sublinear cost

| | |
|---|---|
| Work | D. J. Foster, A. Krishnamurthy, H. Luo, *Model selection for contextual bandits*, arXiv 2019 |
| Identifiers | arXiv 1906.00531 (v3, 14 Nov 2019) |
| Read | arXiv PDF, text layer: §3 (statements of Theorems 2 and 3, and the remarks after them). Not read: the proofs, the other sections |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Theorem 2.** The gap of square loss between two nested linear models is estimated up to $\sqrt d/n$ (up to logarithms) from $n$ observations, given of order $d$ unlabelled contexts.
- **Theorem 3.** ModCB has a regret $\tilde O(T^{2/3}(Kd_{m^\star})^{1/3}m^{\star2/3})$, or $\tilde O(T^{3/4}+\sqrt{Td_{m^\star}})$ for another exploration rate.

## Where Incognita uses it

- P021: related work and table of the techniques, next to `thm:covariates`. No proof uses it.
